import Cap.ActualSliceDiagonalFactor
import Cap.W33SinglePhysicalPencil

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

/-- A real two-by-two joint-support pencil on at most eight visible labels
    splits into two actual independent rank-one supported tests. -/
theorem low_visible_two_by_two_supported_tests_split
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hd : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hrow : finrank K (alg.toCoefficients.supportedTestImage G) = 2)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 8) :
    ∃ A ∈ alg.toCoefficients.supportedTests G,
      ∃ B ∈ alg.toCoefficients.supportedTests G,
        A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let V := alg.visibleTestLabels G
  obtain ⟨E, L, R, j, C, D, H, hLE, hret, hj, hTj, hrj, hcoord,
    hC, hD, hr, hc, hreg, hLD, hH, hshiftRank, hdistinct⟩ :=
    alg.w33_actual_full_read_regular_pencil G hd hcol hrow
  rcases w32_rank_one_shift_dichotomy H hH with hsplit | hnil
  · obtain ⟨a, b, hab, hra, hrb, _⟩ := hsplit
    let A := a • C - D
    let B := b • C - D
    have hA : A ∈ T := T.sub_mem (T.smul_mem a hC) hD
    have hB : B ∈ T := T.sub_mem (T.smul_mem b hC) hD
    have hrA : A.rank = 1 := (hshiftRank a).trans hra
    have hrB : B.rank = 1 := (hshiftRank b).trans hrb
    have hB0 : B ≠ 0 := by
      intro hz
      have hh := (matrix_rank_eq_zero_iff B).mpr hz
      omega
    have hli : LinearIndependent K ![A, B] := by
      rw [linearIndependent_fin2]
      refine ⟨hB0, ?_⟩
      intro c heq
      have heq' : c • B = A := by simpa using heq
      exact hdistinct a b hab c heq'.symm
    exact ⟨A, hA, B, hB, hrA, hrB, hli⟩
  · obtain ⟨a, hrank, hsquare⟩ := hnil
    let Z := a • C - D
    have hZ : Z ∈ T := T.sub_mem (T.smul_mem a hC) hD
    have hCR : C ∈ alg.toCoefficients.supportedTests V := by
      rw [alg.supportedTests_visibleTestLabels G]
      exact hC
    have hZR : Z ∈ alg.toCoefficients.supportedTests V := by
      rw [alg.supportedTests_visibleTestLabels G]
      exact hZ
    have hLZ : L * Z = (a • 1 - H) * (L * C) := by
      simp only [Z, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, hLD]
    have hnorm : (L * Z * R) * (L * C * R)⁻¹ = a • 1 - H := by
      calc
        (L * Z * R) * (L * C * R)⁻¹ = ((a • 1 - H) * (L * C * R)) * (L * C * R)⁻¹ := by
          rw [hLZ]
          simp only [Matrix.mul_assoc]
        _ = a • 1 - H := Matrix.mul_nonsing_inv_cancel_right _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp hreg)
    have hsq : ((L * Z * R) * (L * C * R)⁻¹) *
        ((L * Z * R) * (L * C * R)⁻¹) = 0 := by rw [hnorm]; exact hsquare
    have hrr : ((L * Z * R) * (L * C * R)⁻¹).rank = 1 := by rw [hnorm]; exact hrank
    exact (alg.actual_full_read_chart_no_square_zero_shift V hvis C Z hCR hZR L R hreg
      (fun i ↦ hc i i.property) hsq hrr).elim

/-- Every real two-dimensional supported-test space with at most eight
    visible labels is exactly the span of two independent rank-one tests. -/
theorem low_visible_two_supported_tests_equal_rank_one_span
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hd : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 8) :
    ∃ A ∈ alg.toCoefficients.supportedTests G,
      ∃ B ∈ alg.toCoefficients.supportedTests G,
        A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
        alg.toCoefficients.supportedTests G = Submodule.span K {A, B} := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let R := alg.visibleTestLabels G
  let Hrow := alg.toCoefficients.supportedTestImage G
  let Fcol := matrixColumnSpan T
  have hRT : alg.toCoefficients.supportedTests R = T := alg.supportedTests_visibleTestLabels G
  have hHR : alg.toCoefficients.supportedTestImage R = Hrow := by
    change (⨆ C : alg.toCoefficients.supportedTests R, C.val.vecMulLinear.range) =
      (⨆ C : T, C.val.vecMulLinear.range)
    rw [hRT]
  have hm := alg.supportedTestImage_mass R
  have hv := alg.rotate.finrank_span_coefficients_le_ncard R
  rw [hHR] at hm
  change 3 * finrank K Hrow ≤ finrank K (Submodule.span K (alg.V '' R)) at hm
  change finrank K (Submodule.span K (alg.V '' R)) ≤ R.ncard at hv
  have hrow : finrank K Hrow ≤ 2 := by change R.ncard ≤ 8 at hvis; omega
  have hb := alg.projectedTestPair_budget R Hrow (by rw [hHR])
  change finrank K (Submodule.span K (alg.toCoefficients.projectedTestPair R Hrow '' R)) +
    3 * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) ≤ R.ncard at hb
  have hcolR : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) =
      finrank K Fcol := by rw [hRT]
  rw [hcolR] at hb
  have hcol : finrank K Fcol ≤ 2 := by change R.ncard ≤ 8 at hvis; omega
  have hpair : ∃ A ∈ T, ∃ B ∈ T, A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] := by
    by_cases hs : finrank K Hrow ≤ 1 ∨ finrank K Fcol ≤ 1
    · have hlow := alg.one_dimensional_joint_support_forces_rank_one G hs
      have hdim : 2 ≤ finrank K T := by change finrank K T = 2 at hd; omega
      obtain ⟨v, hvli⟩ := exists_linearIndependent_of_le_finrank hdim
      have hvval : LinearIndependent K (fun i : Fin 2 ↦ (v i).val) := by
        exact hvli.map' T.subtype (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype T))
      let A := (v 0).val
      let B := (v 1).val
      have hA : A ∈ T := (v 0).property
      have hB : B ∈ T := (v 1).property
      have hA0 : A ≠ 0 := by simpa [A] using hvval.ne_zero 0
      have hB0 : B ≠ 0 := by simpa [B] using hvval.ne_zero 1
      have hrA : A.rank = 1 := by
        have hn := (matrix_rank_eq_zero_iff A).not.mpr hA0
        have hh := hlow A hA
        omega
      have hrB : B.rank = 1 := by
        have hn := (matrix_rank_eq_zero_iff B).not.mpr hB0
        have hh := hlow B hB
        omega
      have hli : LinearIndependent K ![A, B] := by
        convert hvval using 1
        funext i
        fin_cases i <;> rfl
      exact ⟨A, hA, B, hB, hrA, hrB, hli⟩
    · have hr2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2 := by
        change finrank K Hrow = 2
        omega
      have hc2 : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 := by
        change finrank K Fcol = 2
        omega
      exact alg.low_visible_two_by_two_supported_tests_split G hd hc2 hr2 hvis
  obtain ⟨A, hA, B, hB, hrA, hrB, hli⟩ := hpair
  have hpairrange : Set.range (![A, B] : Fin 2 → Matrix (Fin 3) (Fin 3) K) = {A, B} := by
    ext Z
    simp [eq_comm, or_comm]
  have hdimspan : finrank K (Submodule.span K ({A, B} : Set (Matrix (Fin 3) (Fin 3) K))) = 2 := by
    rw [← hpairrange]
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  have hspan : Submodule.span K ({A, B} : Set (Matrix (Fin 3) (Fin 3) K)) = T :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨hA, Set.singleton_subset_iff.mpr hB⟩)) (hdimspan.trans hd.symm)
  exact ⟨A, hA, B, hB, hrA, hrB, hli, hspan.symm⟩

/-- An arbitrary real two-dimensional test subspace with at most eight
    visible labels is exactly the span of two rank-one tests. -/
theorem any_low_visible_two_test_space_equal_rank_one_span
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (T : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hd : finrank K T = 2)
    (hvis : {i | ∃ C ∈ T, alg.toCoefficients.gamma C i ≠ 0}.ncard ≤ 8) :
    ∃ A ∈ T, ∃ B ∈ T,
      A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
      T = Submodule.span K {A, B} := by
  classical
  let V : Set I := {i | ∃ C ∈ T, alg.toCoefficients.gamma C i ≠ 0}
  have hle : T ≤ alg.toCoefficients.supportedTests V := by
    intro C hC
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    by_contra hn
    exact hi ⟨C, hC, hn⟩
  have hv : (alg.visibleTestLabels V).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset V)).trans hvis
  have hup := alg.low_visible_supported_tests_dimension_le_two V hv
  have hmono := Submodule.finrank_mono hle
  have hfull : finrank K (alg.toCoefficients.supportedTests V) = 2 := by omega
  have heq : T = alg.toCoefficients.supportedTests V :=
    Submodule.eq_of_le_of_finrank_eq hle (hd.trans hfull.symm)
  obtain ⟨A, hA, B, hB, hrA, hrB, hli, hspan⟩ :=
    alg.low_visible_two_supported_tests_equal_rank_one_span V hfull hv
  exact ⟨A, heq.symm ▸ hA, B, heq.symm ▸ hB, hrA, hrB, hli, heq.trans hspan⟩

/-- Eight actual labels in one physical first-leg plane have an entire
    supported-test space generated by two rank-one tests. -/
theorem eight_plane_supported_tests_equal_rank_one_span
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    ∃ A ∈ alg.toCoefficients.supportedTests G,
      ∃ B ∈ alg.toCoefficients.supportedTests G,
        A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
        alg.toCoefficients.supportedTests G = Submodule.span K {A, B} := by
  have hd := alg.eight_plane_supported_tests_dimension_two hl F hF G hcard hG
  have hv : (alg.visibleTestLabels G).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G)).trans (by omega)
  exact alg.low_visible_two_supported_tests_equal_rank_one_span G hd hv

end MMRank.ExactAlgorithm
