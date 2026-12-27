import Cap.PlaneEightVisibleSixFull

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- Two independent actual supported tests with at most six visible labels
    force a two-dimensional joint row support at length 21; no plane input. -/
theorem six_visible_two_tests_row_dimension
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 := by
  classical
  let R := alg.visibleTestLabels G
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  change R.ncard ≤ 6 at hvis
  change 2 ≤ finrank K T at hT
  have hRT : alg.toCoefficients.supportedTests R = T := alg.supportedTests_visibleTestLabels G
  have hHR : alg.toCoefficients.supportedTestImage R = H := by
    change (⨆ C : alg.toCoefficients.supportedTests R, C.val.vecMulLinear.range) =
      (⨆ C : T, C.val.vecMulLinear.range)
    rw [hRT]
  have hrowle : finrank K H ≤ 2 := by
    have hm := alg.supportedTestImage_mass R
    have hv := alg.rotate.finrank_span_coefficients_le_ncard R
    rw [hHR] at hm
    change 3 * finrank K H ≤ finrank K (Submodule.span K (alg.V '' R)) at hm
    change finrank K (Submodule.span K (alg.V '' R)) ≤ R.ncard at hv
    omega
  have hcap := matrix_space_joint_support_capacity T
  change finrank K T ≤ finrank K (matrixColumnSpan T) * finrank K H at hcap
  have hbud := alg.projectedTestPair_budget R H (by rw [hHR])
  change finrank K (Submodule.span K (alg.toCoefficients.projectedTestPair R H '' R)) +
    3 * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) ≤ R.ncard at hbud
  have hcolR : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) =
      finrank K (matrixColumnSpan T) := by rw [hRT]
  rw [hcolR] at hbud
  have hcolle : finrank K (matrixColumnSpan T) ≤ 2 := by omega
  change finrank K H = 2
  by_contra hn
  have hHle1 : finrank K H ≤ 1 := by omega
  have hHpos : 1 ≤ finrank K H := by nlinarith
  have hH1 : finrank K H = 1 := by omega
  have hcol : finrank K (matrixColumnSpan T) = 2 := by nlinarith
  have hP : Submodule.span K (alg.toCoefficients.projectedTestPair R H '' R) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    omega
  have hV : ∀ i ∈ R, alg.V i ∈ matricesInto (S := Fin 3) H := by
    intro i hi
    have hm : alg.toCoefficients.projectedTestPair R H i ∈
        Submodule.span K (alg.toCoefficients.projectedTestPair R H '' R) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    rw [hP, Submodule.mem_bot] at hm
    obtain ⟨C, hC, hγ⟩ := hi
    have hCR : C ∈ alg.toCoefficients.supportedTests R := hRT.symm ▸ hC
    have hz := DFunLike.congr_fun hm ⟨C, hCR⟩
    change (matricesInto (S := Fin 3) H).mkQ
      (alg.toCoefficients.gamma C i • alg.V i) = 0 at hz
    rw [map_smul] at hz
    exact (Submodule.Quotient.mk_eq_zero _).mp ((smul_eq_zero.mp hz).resolve_left hγ)
  have hH0 : H ≠ ⊥ := by intro hh; rw [hh, finrank_bot] at hH1; omega
  obtain ⟨s, hs, hs0⟩ := H.ne_bot_iff.mp hH0
  have hline := eq_span_singleton_of_mem_of_finrank_eq_one hH1 hs hs0
  have hbound := alg.rotate.row_class_card_le_four_at_twenty_one rfl rfl rfl hl s hs0 R
    (fun i hi ↦ by change alg.V i ∈ _; rw [← hline]; exact hV i hi)
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

def reverseNeighbors (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) :
    ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := alg.reflect.rotate.rotate

theorem reverse_gamma (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (C : Matrix (Fin 3) (Fin 3) K) :
    alg.reverseNeighbors.toCoefficients.gamma C = alg.toCoefficients.gamma C.transpose := by
  ext i
  change trace ((alg.W i).transpose * C) = trace (alg.W i * C.transpose)
  exact trace_transpose_mul (alg.W i) C.transpose

theorem reverse_supported_tests (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) :
    alg.reverseNeighbors.toCoefficients.supportedTests G =
      (alg.toCoefficients.supportedTests G).map
        (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
  ext C
  rw [Coefficients.mem_supportedTests]
  constructor
  · intro h
    refine ⟨C.transpose, ?_, by simp⟩
    change C.transpose ∈ alg.toCoefficients.supportedTests G
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    have hg := congrFun (alg.reverse_gamma C) i
    rw [← hg]
    exact h i hi
  · rintro ⟨D, hD, rfl⟩
    intro i hi
    change alg.reverseNeighbors.toCoefficients.gamma D.transpose i = 0
    have hg := congrFun (alg.reverse_gamma D.transpose) i
    simpa only [Matrix.transpose_transpose] using
      hg.trans ((Coefficients.mem_supportedTests _ _ _).mp hD i hi)

theorem reverse_visible_labels (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) : alg.reverseNeighbors.visibleTestLabels G = alg.visibleTestLabels G := by
  ext i
  constructor
  · rintro ⟨C, hC, hγ⟩
    have hc : C.transpose ∈ alg.toCoefficients.supportedTests G := by
      apply (Coefficients.mem_supportedTests _ _ _).mpr
      intro j hj
      rw [← alg.reverse_gamma C]
      exact (Coefficients.mem_supportedTests _ _ _).mp hC j hj
    exact ⟨C.transpose, hc, by rw [← alg.reverse_gamma C]; exact hγ⟩
  · rintro ⟨C, hC, hγ⟩
    have hc : C.transpose ∈ alg.reverseNeighbors.toCoefficients.supportedTests G := by
      rw [alg.reverse_supported_tests G]
      exact ⟨C, hC, rfl⟩
    refine ⟨C.transpose, hc, ?_⟩
    rw [alg.reverse_gamma, Matrix.transpose_transpose]
    exact hγ

theorem reverse_row_image_eq_column_span
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I) :
    alg.reverseNeighbors.toCoefficients.supportedTestImage G =
      matrixColumnSpan (alg.toCoefficients.supportedTests G) := by
  let T := alg.toCoefficients.supportedTests G
  let e := Submodule.equivMapOfInjective
    (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    (transposeLinearEquiv (Fin 3) (Fin 3) K K).injective T
  change (⨆ C : alg.reverseNeighbors.toCoefficients.supportedTests G, C.val.vecMulLinear.range) = _
  rw [alg.reverse_supported_tests G]
  simpa only [matrixColumnSpan, e, LinearEquiv.coe_toEquiv,
    Submodule.coe_equivMapOfInjective_apply, LinearEquiv.coe_coe,
    transposeLinearEquiv_apply, transposeAddEquiv] using
    (e.toEquiv.iSup_comp (g := fun C ↦ C.val.vecMulLinear.range)).symm

/-- Two actual independent tests and at most six visible labels force both
    joint support dimensions to be two, without a physical-plane input. -/
theorem six_visible_two_tests_both_dimensions
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G))
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 := by
  refine ⟨alg.six_visible_two_tests_row_dimension hl G hT hvis, ?_⟩
  have ht : 2 ≤ finrank K (alg.reverseNeighbors.toCoefficients.supportedTests G) := by
    rw [alg.reverse_supported_tests G, LinearEquiv.finrank_map_eq]
    exact hT
  have hv : (alg.reverseNeighbors.visibleTestLabels G).ncard ≤ 6 := by
    rw [alg.reverse_visible_labels G]
    exact hvis
  have hr := alg.reverseNeighbors.six_visible_two_tests_row_dimension hl G ht hv
  rw [alg.reverse_row_image_eq_column_span G] at hr
  exact hr

/-- The actual eight-plane-label case supplies the two independent tests. -/
theorem eight_labels_six_visible_regular_test
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 ∧
      ∃ C ∈ alg.toCoefficients.supportedTests G, C.rank = 2 := by
  have hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G) := by
    have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
    simp only [Fintype.card_fin, hcard, hl, hF] at he
    omega
  obtain ⟨hr, hc⟩ := alg.six_visible_two_tests_both_dimensions hl G hT hvis
  refine ⟨hr, hc, ?_⟩
  rcases alg.eight_labels_support_alternatives hl F hF G hcard hG with h | h | h
  · omega
  · omega
  · exact h

end MMRank.ExactAlgorithm
