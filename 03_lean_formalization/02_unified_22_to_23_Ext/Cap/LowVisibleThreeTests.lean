import Cap.ThreeTermTestBothSides

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- For any exact algorithm over any field and any length, at least three
    actual supported tests with at most eight visible labels have exactly
    two-dimensional joint row and column supports. -/
theorem low_visible_three_tests_joint_dimensions
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hT : 3 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 8) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 ∧
      finrank K (alg.toCoefficients.supportedTests G) ≤ 4 ∧
      6 ≤ (alg.visibleTestLabels G).ncard := by
  classical
  let R := alg.visibleTestLabels G
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  have hRT : alg.toCoefficients.supportedTests R = T := alg.supportedTests_visibleTestLabels G
  have hHR : alg.toCoefficients.supportedTestImage R = H := by
    change (⨆ C : alg.toCoefficients.supportedTests R, C.val.vecMulLinear.range) =
      (⨆ C : T, C.val.vecMulLinear.range)
    rw [hRT]
  have hm := alg.supportedTestImage_mass R
  have hv := alg.rotate.finrank_span_coefficients_le_ncard R
  rw [hHR] at hm
  change 3 * finrank K H ≤ finrank K (Submodule.span K (alg.V '' R)) at hm
  change finrank K (Submodule.span K (alg.V '' R)) ≤ R.ncard at hv
  have hrow : finrank K H ≤ 2 := by
    change R.ncard ≤ 8 at hvis
    omega
  have hb := alg.projectedTestPair_budget R H (by rw [hHR])
  change finrank K (Submodule.span K (alg.toCoefficients.projectedTestPair R H '' R)) +
    3 * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) ≤ R.ncard at hb
  have hcolR : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) =
      finrank K (matrixColumnSpan T) := by rw [hRT]
  rw [hcolR] at hb
  have hcol : finrank K (matrixColumnSpan T) ≤ 2 := by
    change R.ncard ≤ 8 at hvis
    omega
  have hcap := matrix_space_joint_support_capacity T
  change finrank K T ≤ finrank K (matrixColumnSpan T) * finrank K H at hcap
  change 3 ≤ finrank K T at hT
  have hrow2 : finrank K H = 2 := by nlinarith
  have hcol2 : finrank K (matrixColumnSpan T) = 2 := by nlinarith
  refine ⟨hrow2, hcol2, ?_, ?_⟩
  · change finrank K T ≤ 4
    nlinarith
  · change 6 ≤ R.ncard
    omega

end MMRank.ExactAlgorithm
