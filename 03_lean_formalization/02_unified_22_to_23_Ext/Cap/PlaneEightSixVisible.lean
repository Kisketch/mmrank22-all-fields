import Cap.PlaneEightActualTests
import Cap.PhysicalLineCapacity21

set_option autoImplicit false


namespace MMRank.ExactAlgorithm

open Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

/-- At most six actually visible labels, joint column dimension two and
    eight plane labels force joint row dimension two at length 21. -/
theorem six_visible_excludes_row_line
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hcol : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
      ∃ C ∈ alg.toCoefficients.supportedTests G, C.rank = 2 := by
  classical
  let R := alg.visibleTestLabels G
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  change R.ncard ≤ 6 at hvis
  have hRT : alg.toCoefficients.supportedTests R = T := alg.supportedTests_visibleTestLabels G
  have hRF : ∀ i ∈ R, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F :=
    fun i hi ↦ hG i (alg.visibleTestLabels_subset G hi)
  have hT : 2 ≤ finrank K T := by
    have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
    simp only [Fintype.card_fin, hcard, hl, hF] at he
    change 8 + 3 * 3 + 3 * 2 ≤ 21 + finrank K T at he
    omega
  have hrowle : finrank K H ≤ 2 := by
    have hm := alg.supportedTestImage_mass G
    have hv := alg.rotate.finrank_span_coefficients_le_ncard G
    change 3 * finrank K H ≤ finrank K (Submodule.span K (alg.V '' G)) at hm
    change finrank K (Submodule.span K (alg.V '' G)) ≤ G.ncard at hv
    omega
  have hrowpos : 1 ≤ finrank K H := by
    have hc := alg.supportedTests_capacity F G hG
    change finrank K T ≤ finrank K F * finrank K H at hc
    rw [hF] at hc
    omega
  have hHR : alg.toCoefficients.supportedTestImage R ≤ H := by
    change (⨆ C : alg.toCoefficients.supportedTests R, C.val.vecMulLinear.range) ≤ H
    rw [hRT]
    exact le_rfl
  have hbud := alg.projectedTestPair_budget R H hHR
  change finrank K (Submodule.span K (alg.toCoefficients.projectedTestPair R H '' R)) +
    3 * finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) ≤ R.ncard at hbud
  have hcolR : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests R)) = 2 := by
    rw [hRT]
    exact hcol
  rw [hcolR] at hbud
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
  have hrow : finrank K H = 2 := by
    by_contra hn
    have hH1 : finrank K H = 1 := by omega
    have hH0 : H ≠ ⊥ := by intro hh; rw [hh, finrank_bot] at hH1; omega
    obtain ⟨s, hs, hs0⟩ := H.ne_bot_iff.mp hH0
    have hline := eq_span_singleton_of_mem_of_finrank_eq_one hH1 hs hs0
    have hbound := alg.rotate.row_class_card_le_four_at_twenty_one rfl rfl rfl hl s hs0 R
      (fun i hi ↦ by change alg.V i ∈ _; rw [← hline]; exact hV i hi)
    have hlo : 6 ≤ R.ncard := by omega
    omega
  have hrank := alg.eight_labels_support_alternatives hl F hF G hcard hG
  rcases hrank with hr | hc | hC
  · change finrank K H ≤ 1 at hr
    omega
  · omega
  · exact ⟨hrow, hC⟩

end MMRank.ExactAlgorithm
