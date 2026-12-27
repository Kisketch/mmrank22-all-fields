import Cap.PlaneSixFullSupport
import MMRank.RegularSliceChoice

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- The same six actual labels satisfy simultaneous eigen-equations for a
    non-scalar 2-by-2 operator obtained from two actual supported tests. -/
theorem six_visible_actual_common_eigen_equations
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
      C ∈ alg.toCoefficients.supportedTests G ∧
      D ∈ alg.toCoefficients.supportedTests G ∧ C.rank = 2 ∧
      (∀ i ∈ alg.visibleTestLabels G, alg.toCoefficients.gamma C i ≠ 0) ∧
      (∀ a : K, H ≠ a • 1) ∧ L * D = H * (L * C) ∧
      ∀ i : alg.visibleTestLabels G,
        alg.toCoefficients.gamma D i • (L * alg.U i) -
          alg.toCoefficients.gamma C i • (H * (L * alg.U i)) = 0 := by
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
  refine ⟨E, L, C, D, H, hLE, hret, hU, hC, hD, by simpa using hr, ?_, hH, hLD, he⟩
  intro i hi
  exact hc ⟨i, hi⟩

end MMRank.ExactAlgorithm
