import Cap.PlaneSixAllTestFactor

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- Every actual supported test induces an operator satisfying the same
    six termwise eigen-equations in one nondegenerate actual chart. -/
theorem six_visible_all_actual_tests_common_eigen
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
        ∃ J : Matrix (Fin 2) (Fin 2) K, L * Z = J * (L * C) ∧
          ∀ i : alg.visibleTestLabels G,
            alg.toCoefficients.gamma Z i • (L * alg.U i) -
              alg.toCoefficients.gamma C i • (J * (L * alg.U i)) = 0 := by
  classical
  obtain ⟨E, L, C, D, H, hLE, hret, hU, hX, hC, hD, hr, hc, hH, hLD, he, hf⟩ :=
    alg.six_visible_all_actual_tests_factor_same_chart hl G hT hvis
  refine ⟨E, L, C, D, H, hLE, hret, hU, hX, hC, hD, hr, hc, hH, hLD, he, ?_⟩
  intro Z hZ
  obtain ⟨J, hJ⟩ := hf Z hZ
  refine ⟨J, hJ, ?_⟩
  have hCR : C ∈ alg.toCoefficients.supportedTests (alg.visibleTestLabels G) := by
    rw [alg.supportedTests_visibleTestLabels G]
    exact hC
  have hZR : Z ∈ alg.toCoefficients.supportedTests (alg.visibleTestLabels G) := by
    rw [alg.supportedTests_visibleTestLabels G]
    exact hZ
  exact alg.operator_relation_zero_of_independent_second (alg.visibleTestLabels G)
    C Z hCR hZR L J hJ (alg.six_visible_neighbor_independent hl G hT hvis)

end MMRank.ExactAlgorithm
