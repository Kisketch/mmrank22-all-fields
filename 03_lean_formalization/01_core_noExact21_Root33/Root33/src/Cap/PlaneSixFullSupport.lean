import Cap.PlaneSixVisibleSaturation

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- Every rank-two supported test reads every one of the six real labels. -/
theorem six_visible_rank_two_reads_all
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6)
    (C : Matrix (Fin 3) (Fin 3) K)
    (hC : C ∈ alg.toCoefficients.supportedTests G) (hC2 : C.rank = 2) :
    ∀ i ∈ alg.visibleTestLabels G, alg.toCoefficients.gamma C i ≠ 0 := by
  classical
  let R := alg.visibleTestLabels G
  have hR : R.ncard = 6 := (alg.six_visible_two_tests_saturation hl G hT hvis).1
  have hCR : C ∈ alg.toCoefficients.supportedTests R := by
    rw [alg.supportedTests_visibleTestLabels G]
    exact hC
  intro i hi hzero
  let S := R \ {i}
  have hCS : C ∈ alg.toCoefficients.supportedTests S := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro j hj
    by_cases he : j = i
    · simpa [he] using hzero
    · apply (Coefficients.mem_supportedTests _ _ _).mp hCR j
      intro hjR
      apply hj
      exact ⟨hjR, by simpa using he⟩
  have hle : C.vecMulLinear.range ≤ alg.toCoefficients.supportedTestImage S :=
    le_iSup (fun D : alg.toCoefficients.supportedTests S ↦ D.val.vecMulLinear.range) ⟨C, hCS⟩
  have hr := Submodule.finrank_mono hle
  rw [← matrix_rank_eq_finrank_rowRange, hC2] at hr
  have hm := alg.supportedTestImage_mass S
  have hv := alg.rotate.finrank_span_coefficients_le_ncard S
  change 3 * finrank K (alg.toCoefficients.supportedTestImage S) ≤
    finrank K (Submodule.span K (alg.V '' S)) at hm
  change finrank K (Submodule.span K (alg.V '' S)) ≤ S.ncard at hv
  have hs : S.ncard = 5 := by
    dsimp [S]
    rw [Set.ncard_diff_singleton_of_mem hi]
    change (alg.visibleTestLabels G).ncard = 6 at hR
    omega
  omega

/-- The six actual neighboring factors are linearly independent. -/
theorem six_visible_neighbor_independent
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    LinearIndependent K (fun i : alg.visibleTestLabels G ↦ alg.V i) := by
  classical
  let R := alg.visibleTestLabels G
  obtain ⟨hR, heq⟩ := alg.six_visible_two_tests_saturation hl G hT hvis
  have hr := (alg.six_visible_two_tests_both_dimensions hl G hT hvis).1
  have hd : finrank K (Submodule.span K (alg.V '' R)) = 6 := by
    rw [heq, finrank_matricesInto, hr]
    decide
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [← Set.image_eq_range, Set.fintypeCard_eq_ncard]
  change R.ncard = finrank K (Submodule.span K (alg.V '' R))
  change R.ncard = 6 at hR
  exact hR.trans hd.symm

end MMRank.ExactAlgorithm
