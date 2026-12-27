import Cap.PlaneSevenAxisConcentration
import MMRank.SupportedTestBudgets
import MMRank.RegularMatrixPencil

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- Eight actual labels inside one physical plane at length 21 force two
    independent actual supported tests, one common nonzero right axis, both
    joint row and column dimension bounds, and the whole-axis budget. -/
theorem eight_labels_actual_tests_and_axis
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    (∃ v : Fin 2 → alg.toCoefficients.supportedTests G, LinearIndependent K v) ∧
    finrank K (alg.toCoefficients.supportedTestImage G) ≤ 2 ∧
    ∃ z : Fin 3 → K, z ≠ 0 ∧
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z = 0) ∧
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 2 ∧
      finrank K (Submodule.span K (alg.axisPair G z '' G)) +
        3 * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 8 := by
  classical
  have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
  have hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G) := by
    simp only [Fintype.card_fin, hcard, hl, hF] at he
    omega
  have hrow : finrank K (alg.toCoefficients.supportedTestImage G) ≤ 2 := by
    have hm := alg.supportedTestImage_mass G
    have hv := alg.rotate.finrank_span_coefficients_le_ncard G
    change 3 * finrank K (alg.toCoefficients.supportedTestImage G) ≤
      finrank K (Submodule.span K (alg.V '' G)) at hm
    change finrank K (Submodule.span K (alg.V '' G)) ≤ G.ncard at hv
    omega
  obtain ⟨z, hz0, hz⟩ := alg.exists_common_test_axis_of_card_le_eight G (by omega)
  have hb := alg.axis_pair_budget G z hz
  simp only [Fintype.card_fin, hcard] at hb
  refine ⟨exists_linearIndependent_of_le_finrank hT, hrow, z, hz0, hz, ?_, hb⟩
  omega

/-- Outside the two one-dimensional joint-support exceptions, an actual
    supported test has matrix rank exactly two. -/
theorem eight_labels_support_alternatives
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    finrank K (alg.toCoefficients.supportedTestImage G) ≤ 1 ∨
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1 ∨
      ∃ C ∈ alg.toCoefficients.supportedTests G, C.rank = 2 := by
  classical
  obtain ⟨_, hrow, z, hz0, hz, hcol, _⟩ :=
    alg.eight_labels_actual_tests_and_axis hl F hF G hcard hG
  by_cases hr : finrank K (alg.toCoefficients.supportedTestImage G) ≤ 1
  · exact Or.inl hr
  by_cases hc : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1
  · exact Or.inr (Or.inl hc)
  right
  right
  let T := alg.toCoefficients.supportedTests G
  have hr' : 2 ≤ finrank K (alg.toCoefficients.supportedTestImage G) := by omega
  have hc' : 2 ≤ finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) := by omega
  have htr : 2 ≤ finrank K (matrixColumnSpan
      (T.map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap)) := by
    rw [matrixColumnSpan_transpose]
    exact hr'
  obtain ⟨C, hC, hC2⟩ := exists_rank_ge_two_of_joint_spans T hc' htr
  have hCr : C.vecMulLinear.range ≤ alg.toCoefficients.supportedTestImage G :=
    le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩
  have hbound := Submodule.finrank_mono hCr
  rw [← matrix_rank_eq_finrank_rowRange] at hbound
  exact ⟨C, hC, by omega⟩

/-- Either one-dimensional joint-support exception forces every supported
    test to have rank at most one. This does not exclude the exception. -/
theorem one_dimensional_joint_support_forces_rank_one
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (hsmall : finrank K (alg.toCoefficients.supportedTestImage G) ≤ 1 ∨
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1) :
    ∀ C ∈ alg.toCoefficients.supportedTests G, C.rank ≤ 1 := by
  intro C hC
  let T := alg.toCoefficients.supportedTests G
  rcases hsmall with hr | hc
  · have hm : C.vecMulLinear.range ≤ alg.toCoefficients.supportedTestImage G :=
      le_iSup (fun D : T ↦ D.val.vecMulLinear.range) ⟨C, hC⟩
    have hd := Submodule.finrank_mono hm
    rw [← matrix_rank_eq_finrank_rowRange] at hd
    omega
  · have hm : C.transpose.vecMulLinear.range ≤ matrixColumnSpan T :=
      le_iSup (fun D : T ↦ D.val.transpose.vecMulLinear.range) ⟨C, hC⟩
    have hd := Submodule.finrank_mono hm
    rw [← matrix_rank_eq_finrank_rowRange, Matrix.rank_transpose] at hd
    change finrank K (matrixColumnSpan T) ≤ 1 at hc
    omega

end MMRank.ExactAlgorithm
