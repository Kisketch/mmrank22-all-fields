import Cap.PlaneSixCommuting

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- Every supported test belongs to the same two-dimensional space. -/
theorem six_visible_supported_test_space_dimension_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTests G) = 2 ∧
      ∃ C ∈ alg.toCoefficients.supportedTests G,
        ∃ D ∈ alg.toCoefficients.supportedTests G,
          ∀ Z ∈ alg.toCoefficients.supportedTests G, ∃ r s : K, Z = r • C + s • D := by
  classical
  obtain ⟨E, L, C, D, H, hLE, hret, hU, hX, hC, hD, hr, hc, hH, hLD, he, hf⟩ :=
    alg.six_visible_all_actual_tests_common_eigen hl G hT hvis
  let T := alg.toCoefficients.supportedTests G
  let V := alg.visibleTestLabels G
  let X : V → Matrix (Fin 2) (Fin 3) K := fun i ↦ L * alg.U i
  let t : V → K := fun i ↦ alg.toCoefficients.gamma D i / alg.toCoefficients.gamma C i
  have hV : Fintype.card V = 6 := by
    rw [Set.fintypeCard_eq_ncard]
    exact (alg.six_visible_two_tests_saturation hl G hT hvis).1
  have hfixed (Z : Matrix (Fin 3) (Fin 3) K) (hZ : Z ∈ T) : E * (L * Z) = Z := by
    apply hret
    apply (mem_matricesInto _ _).mpr
    change Z.transpose.vecMulLinear.range ≤ matrixColumnSpan T
    exact le_iSup (fun A : T ↦ A.val.transpose.vecMulLinear.range) ⟨Z, hZ⟩
  have hnormalize (M : Matrix (Fin 2) (Fin 2) K) (Y : Matrix (Fin 2) (Fin 3) K)
      (c d : K) (hn : c ≠ 0) (hh : d • Y - c • (M * Y) = 0) :
      M * Y = (d / c) • Y := by
    have hz := congrArg (fun W : Matrix (Fin 2) (Fin 3) K ↦ c⁻¹ • W) hh
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul, smul_zero] at hz
    simpa only [div_eq_mul_inv, mul_comm] using (sub_eq_zero.mp hz).symm
  have hHact (i : V) : H * X i = t i • X i :=
    hnormalize H (X i) (alg.toCoefficients.gamma C i) (alg.toCoefficients.gamma D i)
      (hc i i.property) (he i)
  have hspan (Z : Matrix (Fin 3) (Fin 3) K) (hZ : Z ∈ T) :
      ∃ r s : K, Z = r • C + s • D := by
    obtain ⟨J, hJ, hJe⟩ := hf Z hZ
    let s : V → K := fun i ↦ alg.toCoefficients.gamma Z i / alg.toCoefficients.gamma C i
    have hJact (i : V) : J * X i = s i • X i :=
      hnormalize J (X i) (alg.toCoefficients.gamma C i) (alg.toCoefficients.gamma Z i)
        (hc i i.property) (hJe i)
    have hcomm : J * H = H * J :=
      commute_of_six_independent_eigenmatrices X s t H J hV hX hHact hJact
    obtain ⟨r, q, hJaff⟩ := commuting_two_by_two_is_affine H J hH hcomm
    refine ⟨r, q, ?_⟩
    have hLZ : L * Z = r • (L * C) + q • (L * D) := by
      rw [hJ, hJaff, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, ← hLD]
    have hh := congrArg (fun W : Matrix (Fin 2) (Fin 3) K ↦ E * W) hLZ
    simpa only [Matrix.mul_add, Matrix.mul_smul, hfixed Z hZ, hfixed C hC,
      hfixed D hD] using hh
  have hle : T ≤ Submodule.span K ({C, D} : Set (Matrix (Fin 3) (Fin 3) K)) := by
    intro Z hZ
    obtain ⟨r, s, rfl⟩ := hspan Z hZ
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hdim := Submodule.finrank_mono hle
  have hs := finrank_span_le_card (R := K) ({C, D} : Set (Matrix (Fin 3) (Fin 3) K))
  have hc2 : ({C, D} : Set (Matrix (Fin 3) (Fin 3) K)).ncard ≤ 2 := by
    have hh := Set.ncard_insert_le C ({D} : Set (Matrix (Fin 3) (Fin 3) K))
    simpa using hh
  simp only [Set.toFinset_card, Set.fintypeCard_eq_ncard] at hs
  change 2 ≤ finrank K T at hT
  refine ⟨by change finrank K T = 2; omega, C, hC, D, hD, ?_⟩
  exact hspan

end MMRank.ExactAlgorithm
