import Cap.LowVisibleDimensionBound
import MMRank.TwoDimensionalResolventGeometry

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

/-- At most eight actual visible labels and exactly two supported tests
    force a nonzero rank-one supported test, without a plane hypothesis. -/
theorem low_visible_two_tests_has_rank_one
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hd : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 8) :
    ∃ C ∈ alg.toCoefficients.supportedTests G, C.rank = 1 := by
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
  by_cases hsmall : finrank K Hrow ≤ 1 ∨ finrank K Fcol ≤ 1
  · have hbot : T ≠ ⊥ := by
      intro hz
      change finrank K T = 2 at hd
      rw [hz, finrank_bot] at hd
      omega
    obtain ⟨C, hC, hC0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hlo := alg.one_dimensional_joint_support_forces_rank_one G hsmall C hC
    have hn := (matrix_rank_eq_zero_iff C).not.mpr hC0
    exact ⟨C, hC, by omega⟩
  have hr2 : finrank K Hrow = 2 := by omega
  have hc2 : finrank K Fcol = 2 := by omega
  have htr : 2 ≤ finrank K (matrixColumnSpan
      (T.map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap)) := by
    rw [matrixColumnSpan_transpose]
    change 2 ≤ finrank K Hrow
    omega
  have hcol2 : 2 ≤ finrank K (matrixColumnSpan T) := by
    change finrank K (matrixColumnSpan T) = 2 at hc2
    omega
  obtain ⟨C0, hC0, hC0lo⟩ := exists_rank_ge_two_of_joint_spans T hcol2 htr
  have hC0le : C0.rank ≤ 2 := by
    have hcr : C0.vecMulLinear.range ≤ Hrow :=
      le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C0, hC0⟩
    have hh := Submodule.finrank_mono hcr
    rw [← matrix_rank_eq_finrank_rowRange] at hh
    omega
  have hC02 : C0.rank = 2 := by omega
  obtain ⟨E, L, _, j, hLE, hret, hj, hTj, hrj, hcoord, haj⟩ :=
    exists_two_sided_slice_chart (Q := Fin 3) T Fcol Hrow 2 2 hc2 hr2
      (by
        intro C hC
        apply (mem_matricesInto Fcol _).mpr
        change C.transpose.vecMulLinear.range ≤ matrixColumnSpan T
        exact le_iSup (fun D : T ↦ D.val.transpose.vecMulLinear.range) ⟨C, hC⟩)
      (by
        intro C hC
        apply (mem_matricesInto Hrow _).mpr
        exact le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩)
  let γ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (R → K) :=
    LinearMap.pi fun i : R ↦ (LinearMap.proj i.val).comp alg.toCoefficients.gamma
  have hγ : ∀ i : R, ∃ C ∈ T, γ C i ≠ 0 := by
    intro i
    obtain ⟨C, hC, hg⟩ := i.property
    exact ⟨C, hC, hg⟩
  have hreg : ∃ C ∈ T, C.rank = Fintype.card (Fin 2) :=
    ⟨C0, hC0, by simpa using hC02⟩
  change finrank K T = 2 at hd
  obtain ⟨C, hC, D, hD, J, hCr, hCc, hLD, hJ, hDC⟩ :=
    exists_regular_slice_pair T j L hj hTj (by omega) hrj haj γ hγ hreg
  obtain ⟨a, b, hdet, hCH, hra, hrb⟩ := exists_twoDimensional_resolvent_roots J hJ
  let A := D - a • C
  have hA : A ∈ T := T.sub_mem hD (T.smul_mem a hC)
  have hA0 : A ≠ 0 := hDC a
  have hAcol : A.transpose ∈ matricesInto Fcol := by
    apply (mem_matricesInto Fcol _).mpr
    change A.transpose.vecMulLinear.range ≤ matrixColumnSpan T
    exact le_iSup (fun D : T ↦ D.val.transpose.vecMulLinear.range) ⟨A, hA⟩
  have hLA : L * A = (J - a • 1) * (L * C) := by
    simp only [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, hLD]
  have hneg : (-1 : K) • (a • (1 : Matrix (Fin 2) (Fin 2) K) - J) = J - a • 1 := by
    simp only [neg_smul, one_smul, neg_sub]
  have hshift : (J - a • 1).rank = 1 := by
    rw [← hneg, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))]
    exact hra
  have hrank : A.rank ≤ 1 := by
    calc
      A.rank = (E * (L * A)).rank := congrArg Matrix.rank (hret A hAcol).symm
      _ ≤ (L * A).rank := Matrix.rank_mul_le_right E (L * A)
      _ = ((J - a • 1) * (L * C)).rank := by rw [hLA]
      _ ≤ (J - a • 1).rank := Matrix.rank_mul_le_left _ _
      _ = 1 := hshift
  have hn := (matrix_rank_eq_zero_iff A).not.mpr hA0
  exact ⟨A, hA, by omega⟩

/-- Every actual eight-label first-leg physical plane has a rank-one test;
    the result does not assume a six-visible configuration. -/
theorem eight_plane_has_rank_one_supported_test
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    ∃ C ∈ alg.toCoefficients.supportedTests G, C.rank = 1 := by
  have hd := alg.eight_plane_supported_tests_dimension_two hl F hF G hcard hG
  have hv : (alg.visibleTestLabels G).ncard ≤ 8 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G)).trans (by omega)
  exact alg.low_visible_two_tests_has_rank_one G hd hv

end MMRank.ExactAlgorithm
