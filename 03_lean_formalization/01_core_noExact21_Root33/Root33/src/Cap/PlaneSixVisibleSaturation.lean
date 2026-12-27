import Cap.PlaneSixVisibleTwoTests

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- The actual six visible labels saturate the full neighboring matrix space. -/
theorem six_visible_two_tests_saturation
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    (alg.visibleTestLabels G).ncard = 6 ∧
    Submodule.span K (alg.V '' alg.visibleTestLabels G) =
      matricesInto (S := Fin 3) (alg.toCoefficients.supportedTestImage G) := by
  classical
  let R := alg.visibleTestLabels G
  let H := alg.toCoefficients.supportedTestImage G
  have hR : alg.toCoefficients.supportedTests R = alg.toCoefficients.supportedTests G :=
    alg.supportedTests_visibleTestLabels G
  have hHR : alg.toCoefficients.supportedTestImage R = H := by
    change (⨆ C : alg.toCoefficients.supportedTests R, C.val.vecMulLinear.range) =
      (⨆ C : alg.toCoefficients.supportedTests G, C.val.vecMulLinear.range)
    rw [hR]
  have hH : finrank K H = 2 := (alg.six_visible_two_tests_both_dimensions hl G hT hvis).1
  have hle := alg.matricesInto_supportedTestImage_le_span R
  rw [hHR] at hle
  have hdim : finrank K (matricesInto (S := Fin 3) H) = 6 := by
    rw [finrank_matricesInto, hH]
    decide
  have hspanle := alg.rotate.finrank_span_coefficients_le_ncard R
  change finrank K (Submodule.span K (alg.V '' R)) ≤ R.ncard at hspanle
  have hm := Submodule.finrank_mono hle
  rw [hdim] at hm
  change R.ncard ≤ 6 at hvis
  have hs : finrank K (Submodule.span K (alg.V '' R)) = 6 := by omega
  refine ⟨by change R.ncard = 6; omega, ?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hs.symm)).symm

/-- The regular test exists without any physical-plane or eight-label input. -/
theorem six_visible_two_tests_rank_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ C ∈ alg.toCoefficients.supportedTests G, C.rank = 2 := by
  obtain ⟨hr, hc⟩ := alg.six_visible_two_tests_both_dimensions hl G hT hvis
  let T := alg.toCoefficients.supportedTests G
  have htr : 2 ≤ finrank K (matrixColumnSpan
      (T.map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap)) := by
    rw [matrixColumnSpan_transpose]
    change 2 ≤ finrank K (alg.toCoefficients.supportedTestImage G)
    omega
  have hcol : 2 ≤ finrank K (matrixColumnSpan T) := by
    change 2 ≤ finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G))
    omega
  obtain ⟨C, hC, hC2⟩ := exists_rank_ge_two_of_joint_spans T hcol htr
  have hCr : C.vecMulLinear.range ≤ alg.toCoefficients.supportedTestImage G :=
    le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩
  have hbound := Submodule.finrank_mono hCr
  rw [← matrix_rank_eq_finrank_rowRange] at hbound
  exact ⟨C, hC, by omega⟩

/-- A rank-two test and a second independent actual test form a regular pair. -/
theorem six_visible_two_tests_regular_pair
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    ∃ C ∈ alg.toCoefficients.supportedTests G,
      ∃ D ∈ alg.toCoefficients.supportedTests G,
        C.rank = 2 ∧ D ∉ Submodule.span K ({C} : Set (Matrix (Fin 3) (Fin 3) K)) := by
  obtain ⟨C, hC, hC2⟩ := alg.six_visible_two_tests_rank_two hl G hT hvis
  have hd : finrank K (Submodule.span K ({C} : Set (Matrix (Fin 3) (Fin 3) K))) ≤ 1 := by
    simpa using (finrank_span_le_card ({C} : Set (Matrix (Fin 3) (Fin 3) K)))
  have hn : ¬ alg.toCoefficients.supportedTests G ≤
      Submodule.span K ({C} : Set (Matrix (Fin 3) (Fin 3) K)) := by
    intro hle
    have hm := Submodule.finrank_mono hle
    omega
  obtain ⟨D, hD, hDnot⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  exact ⟨C, hC, D, hD, hC2, hDnot⟩

end MMRank.ExactAlgorithm
