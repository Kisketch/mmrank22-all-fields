import Cap.PlaneEightSixVisible

set_option autoImplicit false


namespace MMRank

open Matrix Module

variable {K P S : Type*} [Field K] [Fintype P] [Fintype S]

/-- A matrix space embeds in the maps between its actual joint column and row supports. -/
theorem matrix_space_joint_support_capacity (T : Submodule K (Matrix P S K)) :
    finrank K T ≤ finrank K (matrixColumnSpan T) *
      finrank K ↥(⨆ C : T, C.val.vecMulLinear.range) := by
  let F := matrixColumnSpan T
  let H := ⨆ C : T, C.val.vecMulLinear.range
  let f := rowLinearEquiv.toLinearMap.comp T.subtype
  have hr (C : T) : (f C).range ≤ H := by
    change (rowLinearEquiv C.val).range ≤ H
    rw [rowLinearEquiv_apply]
    exact le_iSup (fun D : T ↦ D.val.vecMulLinear.range) C
  have hk (C : T) : F.orthogonalBilin (dotProductBilin K K) ≤ (f C).ker := by
    intro x hx
    change (rowLinearEquiv C.val) x = 0
    rw [rowLinearEquiv_apply]
    ext s
    change x ⬝ᵥ C.val.transpose s = 0
    simpa only [dotProductBilin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_comm] using
      hx _ (mem_matrixColumnSpan T C s)
  have hb := finrank_le_annihilator_capacity _ _ f
    (rowLinearEquiv.injective.comp (Submodule.injective_subtype _)) hr hk
  have hd := finrank_coordinateOrthogonal F
  have hf := Submodule.finrank_le F
  change finrank K (Submodule.orthogonalBilin (dotProductBilin K K) F) = _ at hd
  simp only [Module.finrank_fintype_fun_eq_card] at hb hf
  rw [hd, Nat.sub_sub_self hf] at hb
  exact hb

namespace ExactAlgorithm

variable {I : Type*} [Fintype I]

/-- At length 21, eight plane labels with at most six visible labels force
    joint row dimension two, without a separate joint-column hypothesis. -/
theorem six_visible_forces_row_dimension_two
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hcard : G.ncard = 8)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hvis : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  obtain ⟨_, hHle, _, _, _, hcolle, _⟩ :=
    alg.eight_labels_actual_tests_and_axis hl F hF G hcard hG
  have hT : 2 ≤ finrank K T := by
    have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
    simp only [Fintype.card_fin, hcard, hl, hF] at he
    change 8 + 3 * 3 + 3 * 2 ≤ 21 + finrank K T at he
    omega
  have hcap := matrix_space_joint_support_capacity T
  change finrank K T ≤ finrank K (matrixColumnSpan T) * finrank K H at hcap
  have hcolle' : finrank K (matrixColumnSpan T) ≤ 2 := hcolle
  have hHle' : finrank K H ≤ 2 := hHle
  change finrank K H = 2
  by_contra hne
  have hH1 : finrank K H ≤ 1 := by omega
  have hcol : finrank K (matrixColumnSpan T) = 2 := by nlinarith
  have hforced := (alg.six_visible_excludes_row_line hl F hF G hcard hG hcol hvis).1
  change finrank K H = 2 at hforced
  omega

end ExactAlgorithm
end MMRank
