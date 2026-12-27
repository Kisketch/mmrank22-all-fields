import Cap.PlaneSixThreeTermTests
import MMRank.RegularSliceChoice

set_option autoImplicit false


namespace MMRank

open Matrix Module

variable {K P S : Type*} [Field K] [Fintype P] [Fintype S]

/-- A rank-two test in an exact two-by-two chart factors every other charted
    test through its left coordinate matrix, using the same fixed chart. -/
theorem all_tests_factor_through_regular_chart
    (T : Submodule K (Matrix P S K))
    (j : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix P S K)
    (L : Matrix (Fin 2) P K)
    (hTj : T ≤ j.range)
    (hrank : ∀ C, (j C).rank = C.rank)
    (haction : ∀ H C, L * j (H * C) = H * (L * j C))
    (C : Matrix P S K) (hC : C ∈ T) (hC2 : C.rank = 2) :
    ∀ Z ∈ T, ∃ J : Matrix (Fin 2) (Fin 2) K, L * Z = J * (L * C) := by
  classical
  obtain ⟨C0, hC0⟩ := hTj hC
  have hunit : IsUnit C0 := (matrix_isUnit_iff_rank_eq_card C0).mpr (by
    rw [← hrank C0, hC0, hC2]
    decide)
  intro Z hZ
  obtain ⟨Z0, hZ0⟩ := hTj hZ
  let J := Z0 * C0⁻¹
  have hJC : J * C0 = Z0 :=
    Matrix.nonsing_inv_mul_cancel_right C0 Z0 ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  refine ⟨J, ?_⟩
  calc
    L * Z = L * j Z0 := by rw [hZ0]
    _ = L * j (J * C0) := by rw [hJC]
    _ = J * (L * j C0) := haction J C0
    _ = J * (L * C) := by rw [hC0]

end MMRank

namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- The common actual eigen chart also factors every actual supported test
    through the same full-rank test. -/
theorem six_visible_all_actual_tests_factor_same_chart
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ (E : Matrix (Fin 3) (Fin 2) K) (L : Matrix (Fin 2) (Fin 3) K)
      (C D : Matrix (Fin 3) (Fin 3) K) (H : Matrix (Fin 2) (Fin 2) K),
      L * E = 1 ∧
      (∀ A : Matrix (Fin 3) (Fin 3) K,
        A.transpose ∈ matricesInto (matrixColumnSpan (alg.toCoefficients.supportedTests G)) →
        E * (L * A) = A) ∧
      (∀ i ∈ alg.visibleTestLabels G, E * (L * alg.U i) = alg.U i) ∧
      LinearIndependent K (fun i : alg.visibleTestLabels G ↦ L * alg.U i) ∧
      C ∈ alg.toCoefficients.supportedTests G ∧ D ∈ alg.toCoefficients.supportedTests G ∧
      C.rank = 2 ∧ (∀ i ∈ alg.visibleTestLabels G, alg.toCoefficients.gamma C i ≠ 0) ∧
      (∀ a : K, H ≠ a • 1) ∧ L * D = H * (L * C) ∧
      (∀ i : alg.visibleTestLabels G,
        alg.toCoefficients.gamma D i • (L * alg.U i) -
          alg.toCoefficients.gamma C i • (H * (L * alg.U i)) = 0) ∧
      ∀ Z ∈ alg.toCoefficients.supportedTests G,
        ∃ J : Matrix (Fin 2) (Fin 2) K, L * Z = J * (L * C) := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let F := matrixColumnSpan T
  let R := alg.toCoefficients.supportedTestImage G
  let V := alg.visibleTestLabels G
  obtain ⟨hR, hF⟩ := alg.six_visible_two_tests_both_dimensions hl G hT hvis
  obtain ⟨E, L, _, j, hLE, hret, hj, hTj, hrj, hcoord, haj⟩ :=
    exists_two_sided_slice_chart (Q := Fin 3) T F R 2 2 hF hR
      (by
        intro C hC
        apply (mem_matricesInto F _).mpr
        change C.transpose.vecMulLinear.range ≤ matrixColumnSpan T
        exact le_iSup (fun D : T ↦ D.val.transpose.vecMulLinear.range) ⟨C, hC⟩)
      (by
        intro C hC
        apply (mem_matricesInto R _).mpr
        exact le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩)
  let γ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (V → K) :=
    LinearMap.pi fun i : V ↦ (LinearMap.proj i.val).comp alg.toCoefficients.gamma
  have hγ : ∀ i : V, ∃ C ∈ T, γ C i ≠ 0 := by
    intro i
    obtain ⟨C, hC, hg⟩ := i.property
    exact ⟨C, hC, hg⟩
  have hreg : ∃ C ∈ T, C.rank = Fintype.card (Fin 2) := by
    obtain ⟨C, hC, hr⟩ := alg.six_visible_two_tests_rank_two hl G hT hvis
    exact ⟨C, hC, by simpa using hr⟩
  obtain ⟨C, hC, D, hD, H, hr, hc, hLD, hH, hDC⟩ :=
    exists_regular_slice_pair T j L hj hTj hT hrj haj γ hγ hreg
  have hCR : C ∈ alg.toCoefficients.supportedTests V := by
    rw [alg.supportedTests_visibleTestLabels G]
    exact hC
  have hDR : D ∈ alg.toCoefficients.supportedTests V := by
    rw [alg.supportedTests_visibleTestLabels G]
    exact hD
  have hVi := alg.six_visible_neighbor_independent hl G hT hvis
  have he := alg.operator_relation_zero_of_independent_second V C D hCR hDR L H hLD hVi
  have ht : 2 ≤ finrank K (alg.reverseNeighbors.toCoefficients.supportedTests G) := by
    rw [alg.reverse_supported_tests G, LinearEquiv.finrank_map_eq]
    exact hT
  have hv : (alg.reverseNeighbors.visibleTestLabels G).ncard ≤ 6 := by
    rw [alg.reverse_visible_labels G]
    exact hvis
  have hs := (alg.reverseNeighbors.six_visible_two_tests_saturation hl G ht hv).2
  rw [alg.reverse_visible_labels G, alg.reverse_row_image_eq_column_span G] at hs
  have hU (i : I) (hi : i ∈ V) : E * (L * alg.U i) = alg.U i := by
    have hm : alg.reverseNeighbors.V i ∈
        Submodule.span K (alg.reverseNeighbors.V '' V) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    rw [hs] at hm
    change (alg.U i).transpose ∈ matricesInto F at hm
    exact hret _ hm
  have hX := alg.six_visible_first_factors_independent_of_retraction hl G hT hvis E L hU
  have hf := all_tests_factor_through_regular_chart T j L hTj hrj haj C hC (by simpa using hr)
  refine ⟨E, L, C, D, H, hLE, hret, hU, hX, hC, hD, by simpa using hr, ?_, hH, hLD, he, hf⟩
  intro i hi
  exact hc ⟨i, hi⟩

end MMRank.ExactAlgorithm
