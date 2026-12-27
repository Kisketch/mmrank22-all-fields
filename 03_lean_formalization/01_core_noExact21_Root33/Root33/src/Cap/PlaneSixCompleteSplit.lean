import Cap.PlaneSixTestDimension
import Cap.PlaneSixThreeTermTests

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

/-- The whole actual test space is exactly the span of two independent
    rank-one tests with disjoint three-label supports. -/
theorem six_visible_supported_tests_equal_three_plus_three_span
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTests G) = 2 ∧
      ∃ A ∈ alg.toCoefficients.supportedTests G,
        ∃ B ∈ alg.toCoefficients.supportedTests G,
          A.rank = 1 ∧ B.rank = 1 ∧
          {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
          {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
          Disjoint {i | alg.toCoefficients.gamma A i ≠ 0}
            {i | alg.toCoefficients.gamma B i ≠ 0} ∧
          LinearIndependent K ![A, B] ∧
          alg.toCoefficients.supportedTests G = Submodule.span K {A, B} ∧
          ∀ Z ∈ alg.toCoefficients.supportedTests G, ∃ r s : K, Z = r • A + s • B := by
  classical
  have hd := (alg.six_visible_supported_test_space_dimension_two hl G hT hvis).1
  obtain ⟨A, hA, B, hB, hrA, hrB, hcA, hcB, hdis, hli⟩ :=
    alg.six_visible_two_disjoint_three_term_rank_one_tests hl G hT hvis
  have hpair : Set.range (![A, B] : Fin 2 → Matrix (Fin 3) (Fin 3) K) = {A, B} := by
    ext Z
    simp [eq_comm, or_comm]
  have hdim : finrank K (Submodule.span K ({A, B} : Set (Matrix (Fin 3) (Fin 3) K))) = 2 := by
    rw [← hpair]
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  have hspan : Submodule.span K ({A, B} : Set (Matrix (Fin 3) (Fin 3) K)) =
      alg.toCoefficients.supportedTests G :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨hA, Set.singleton_subset_iff.mpr hB⟩)) (hdim.trans hd.symm)
  refine ⟨hd, A, hA, B, hB, hrA, hrB, hcA, hcB, hdis, hli, hspan.symm, ?_⟩
  intro Z hZ
  have hz : Z ∈ Submodule.span K ({A, B} : Set (Matrix (Fin 3) (Fin 3) K)) := by
    rw [hspan]
    exact hZ
  obtain ⟨r, s, hrs⟩ := (Submodule.mem_span_pair).mp hz
  exact ⟨r, s, hrs.symm⟩

end MMRank.ExactAlgorithm
