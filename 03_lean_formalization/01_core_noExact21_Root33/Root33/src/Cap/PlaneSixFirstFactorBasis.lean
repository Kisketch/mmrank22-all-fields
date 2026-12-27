import Cap.PlaneSixCommonEigen

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- Any chart that really retracts these labels makes their first factors
    independent; in particular this applies to the common eigen chart. -/
theorem six_visible_first_factors_independent_of_retraction
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6)
    (E : Matrix (Fin 3) (Fin 2) K) (L : Matrix (Fin 2) (Fin 3) K)
    (hU : ∀ i ∈ alg.visibleTestLabels G, E * (L * alg.U i) = alg.U i) :
    LinearIndependent K (fun i : alg.visibleTestLabels G ↦ L * alg.U i) := by
  classical
  have ht : 2 ≤ finrank K (alg.reverseNeighbors.toCoefficients.supportedTests G) := by
    rw [alg.reverse_supported_tests G, LinearEquiv.finrank_map_eq]
    exact hT
  have hv : (alg.reverseNeighbors.visibleTestLabels G).ncard ≤ 6 := by
    rw [alg.reverse_visible_labels G]
    exact hvis
  have hrev := alg.reverseNeighbors.six_visible_neighbor_independent hl G ht hv
  rw [alg.reverse_visible_labels G] at hrev
  change LinearIndependent K (fun i : alg.visibleTestLabels G ↦ (alg.U i).transpose) at hrev
  have hUi : LinearIndependent K (fun i : alg.visibleTestLabels G ↦ alg.U i) := by
    apply LinearIndependent.of_comp (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    simpa only [Function.comp_def, LinearEquiv.coe_coe, transposeLinearEquiv_apply,
      transposeAddEquiv] using hrev
  apply LinearIndependent.of_comp (mulLeftLinearMap (Fin 3) K E)
  simpa only [Function.comp_def, mulLeftLinearMap_apply, hU _ (Subtype.property _)] using hUi

/-- The actual six first factors become a basis in the same retracted chart. -/
theorem six_visible_first_factor_coordinates_independent
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ (E : Matrix (Fin 3) (Fin 2) K) (L : Matrix (Fin 2) (Fin 3) K),
      L * E = 1 ∧
      (∀ i ∈ alg.visibleTestLabels G, E * (L * alg.U i) = alg.U i) ∧
      LinearIndependent K (fun i : alg.visibleTestLabels G ↦ L * alg.U i) := by
  classical
  obtain ⟨E, L, C, D, H, hLE, hret, hU, hC, hD, hr, hc, hH, hLD, he⟩ :=
    alg.six_visible_actual_common_eigen_equations hl G hT hvis
  exact ⟨E, L, hLE, hU, alg.six_visible_first_factors_independent_of_retraction hl G hT hvis E L hU⟩

/-- The six independent actual first factors obey one common non-scalar
    eigen-operator equation in the very same retracted chart. -/
theorem six_visible_independent_common_eigen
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
      ∀ i : alg.visibleTestLabels G,
        alg.toCoefficients.gamma D i • (L * alg.U i) -
          alg.toCoefficients.gamma C i • (H * (L * alg.U i)) = 0 := by
  obtain ⟨E, L, C, D, H, hLE, hret, hU, hC, hD, hr, hc, hH, hLD, he⟩ :=
    alg.six_visible_actual_common_eigen_equations hl G hT hvis
  exact ⟨E, L, C, D, H, hLE, hret, hU,
    alg.six_visible_first_factors_independent_of_retraction hl G hT hvis E L hU,
    hC, hD, hr, hc, hH, hLD, he⟩

end MMRank.ExactAlgorithm
