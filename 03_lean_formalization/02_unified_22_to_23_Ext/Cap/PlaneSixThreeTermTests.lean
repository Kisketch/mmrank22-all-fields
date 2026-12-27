import Cap.PlaneSixEigenSplit

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- Every actual test pays three labels per unit of matrix rank. -/
theorem actual_test_rank_support_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (C : Matrix (Fin 3) (Fin 3) K) :
    3 * C.rank ≤ {i | alg.toCoefficients.gamma C i ≠ 0}.ncard := by
  classical
  let S : Set I := {i | alg.toCoefficients.gamma C i ≠ 0}
  have hCS : C ∈ alg.toCoefficients.supportedTests S := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    simpa [S] using hi
  have hle : C.vecMulLinear.range ≤ alg.toCoefficients.supportedTestImage S :=
    le_iSup (fun D : alg.toCoefficients.supportedTests S ↦ D.val.vecMulLinear.range) ⟨C, hCS⟩
  have hr := Submodule.finrank_mono hle
  rw [← matrix_rank_eq_finrank_rowRange] at hr
  have hm := alg.supportedTestImage_mass S
  have hv := alg.rotate.finrank_span_coefficients_le_ncard S
  change 3 * finrank K (alg.toCoefficients.supportedTestImage S) ≤
    finrank K (Submodule.span K (alg.V '' S)) at hm
  change finrank K (Submodule.span K (alg.V '' S)) ≤ S.ncard at hv
  change 3 * C.rank ≤ S.ncard
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

/-- The two actual tests have rank one and disjoint three-label supports. -/
theorem six_visible_two_disjoint_three_term_rank_one_tests
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ A ∈ alg.toCoefficients.supportedTests G,
      ∃ B ∈ alg.toCoefficients.supportedTests G,
        A.rank = 1 ∧ B.rank = 1 ∧
        {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
        {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
        Disjoint {i | alg.toCoefficients.gamma A i ≠ 0}
          {i | alg.toCoefficients.gamma B i ≠ 0} ∧
        LinearIndependent K ![A, B] := by
  classical
  obtain ⟨C, hC, D, hD, a, b, hr, hab, hc, hroot, ha, hb⟩ :=
    alg.six_visible_actual_readout_three_plus_three hl G hT hvis
  let V := alg.visibleTestLabels G
  let A := D - a • C
  let B := D - b • C
  have hAT : A ∈ alg.toCoefficients.supportedTests G :=
    (alg.toCoefficients.supportedTests G).sub_mem hD
      ((alg.toCoefficients.supportedTests G).smul_mem a hC)
  have hBT : B ∈ alg.toCoefficients.supportedTests G :=
    (alg.toCoefficients.supportedTests G).sub_mem hD
      ((alg.toCoefficients.supportedTests G).smul_mem b hC)
  have hga (i : I) : alg.toCoefficients.gamma A i =
      alg.toCoefficients.gamma D i - a * alg.toCoefficients.gamma C i := by
    simp [A, map_sub, map_smul, smul_eq_mul]
  have hgb (i : I) : alg.toCoefficients.gamma B i =
      alg.toCoefficients.gamma D i - b * alg.toCoefficients.gamma C i := by
    simp [B, map_sub, map_smul, smul_eq_mul]
  have hAon (i : V) : alg.toCoefficients.gamma A i ≠ 0 ↔
      alg.toCoefficients.gamma D i = b * alg.toCoefficients.gamma C i := by
    constructor
    · intro hn
      rcases hroot i with h1 | h2
      · exfalso
        apply hn
        rw [hga, h1, sub_self]
      · exact h2
    · intro h2
      rw [hga, h2]
      have hn := mul_ne_zero (sub_ne_zero.mpr hab.symm) (hc i i.property)
      simpa only [sub_mul] using hn
  have hBon (i : V) : alg.toCoefficients.gamma B i ≠ 0 ↔
      alg.toCoefficients.gamma D i = a * alg.toCoefficients.gamma C i := by
    constructor
    · intro hn
      rcases hroot i with h1 | h2
      · exact h1
      · exfalso
        apply hn
        rw [hgb, h2, sub_self]
    · intro h1
      rw [hgb, h1]
      have hn := mul_ne_zero (sub_ne_zero.mpr hab) (hc i i.property)
      simpa only [sub_mul] using hn
  have hAset : {i | alg.toCoefficients.gamma A i ≠ 0} =
      Subtype.val '' {i : V | alg.toCoefficients.gamma D i = b * alg.toCoefficients.gamma C i} := by
    ext i
    constructor
    · intro hi
      have hiv : i ∈ V := ⟨A, hAT, hi⟩
      exact ⟨⟨i, hiv⟩, (hAon ⟨i, hiv⟩).mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hAon i).mpr hi
  have hBset : {i | alg.toCoefficients.gamma B i ≠ 0} =
      Subtype.val '' {i : V | alg.toCoefficients.gamma D i = a * alg.toCoefficients.gamma C i} := by
    ext i
    constructor
    · intro hi
      have hiv : i ∈ V := ⟨B, hBT, hi⟩
      exact ⟨⟨i, hiv⟩, (hBon ⟨i, hiv⟩).mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hBon i).mpr hi
  have hAc : {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 := by
    rw [hAset, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hb
  have hBc : {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 := by
    rw [hBset, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact ha
  have hAn : A ≠ 0 := by
    intro hz
    have hs : {i | alg.toCoefficients.gamma A i ≠ 0} = ∅ := by
      ext i
      simp [hz]
    rw [hs, Set.ncard_empty] at hAc
    omega
  have hBn : B ≠ 0 := by
    intro hz
    have hs : {i | alg.toCoefficients.gamma B i ≠ 0} = ∅ := by
      ext i
      simp [hz]
    rw [hs, Set.ncard_empty] at hBc
    omega
  have hAr : A.rank = 1 := by
    have hm := alg.actual_test_rank_support_budget A
    have hn := (matrix_rank_eq_zero_iff A).not.mpr hAn
    omega
  have hBr : B.rank = 1 := by
    have hm := alg.actual_test_rank_support_budget B
    have hn := (matrix_rank_eq_zero_iff B).not.mpr hBn
    omega
  have hdis : ∀ i, alg.toCoefficients.gamma A i ≠ 0 → alg.toCoefficients.gamma B i = 0 := by
    intro i hi
    have hiv : i ∈ V := ⟨A, hAT, hi⟩
    have hh := (hAon ⟨i, hiv⟩).mp hi
    rw [hgb, hh, sub_self]
  have hdisjoint : Disjoint {i | alg.toCoefficients.gamma A i ≠ 0}
      {i | alg.toCoefficients.gamma B i ≠ 0} := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    exact hj (hdis i hi)
  have hli : LinearIndependent K ![A, B] := by
    rw [linearIndependent_fin2]
    refine ⟨hBn, ?_⟩
    intro k heq
    have heq' : k • B = A := by simpa using heq
    obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < {i | alg.toCoefficients.gamma A i ≠ 0}.ncard by omega)
    have hz : alg.toCoefficients.gamma A i = 0 := by
      rw [← heq', map_smul]
      simp [hdis i hi]
    exact hi hz
  exact ⟨A, hAT, B, hBT, hAr, hBr, hAc, hBc, hdisjoint, hli⟩

end MMRank.ExactAlgorithm
