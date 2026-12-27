import R21.EXTransfer
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)}

def Avoids (S : Submodule K (Box K)) (η : Col K) : Prop :=
  ∀ X ∈ S, (∀ t, X *ᵥ t ∈ K ∙ η) → X = 0

open MvPolynomial

theorem avoid_col (hd : finrank K S ≤ 3) (A : Box K) (ha : A ∈ S) (hu : IsUnit A)
    (j : Fin 3) : ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, eval η p ≠ 0 →
      ∀ Y ∈ S, (∀ t, Y *ᵥ t ∈ K ∙ η) → Y *ᵥ Pi.single j 1 = 0 := by
  let e : Col K := Pi.single j 1
  let F := ((Matrix.mulVecBilin K K).flip e).domRestrict S
  by_cases hs : Function.Surjective F
  · have he : finrank K S = finrank K (Col K) := le_antisymm
      (by rw [Module.finrank_pi,Fintype.card_fin];exact hd)
      (LinearMap.finrank_le_finrank_of_surjective hs)
    have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
    let E := LinearEquiv.ofBijective F ⟨hi,hs⟩
    let a : S := ⟨A,ha⟩
    let x := E a
    have hn : ¬ (⊤ : Submodule K (Col K)) ≤ K ∙ x := by
      intro hl
      have hh := Submodule.finrank_mono hl
      have hx : x ≠ 0 := by
        intro hz
        have he' : A *ᵥ e = 0 := hz
        have h0 := Matrix.mulVec_injective_iff_isUnit.mpr hu (he'.trans (mulVec_zero A).symm)
        have hp := congrFun h0 j
        simp [e] at hp
      rw [finrank_top,Module.finrank_pi,Fintype.card_fin,finrank_span_singleton hx] at hh
      omega
    obtain ⟨v,hv⟩ : ∃ v : Col K, v ∉ K ∙ x := by
      by_contra! hx;exact hn (fun u _ => hx u)
    obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
    let M := Matrix.toLin'.symm (((Matrix.mulVecBilin K K).flip y).comp
      (S.subtype.comp E.symm.toLinearMap))
    have hm (z : Col K) : M *ᵥ z = (E.symm z).val *ᵥ y := by
      change Matrix.toLin' M z = _
      unfold M
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hnx : x ≠ 0 := by
      intro hz
      have h0 : A *ᵥ e = 0 := hz
      have hh := Matrix.mulVec_injective_iff_isUnit.mpr hu (h0.trans (mulVec_zero A).symm)
      have := congrFun hh j
      simp [e] at this
    obtain ⟨b,hb⟩ : ∃ b, bracket x (M *ᵥ x) b ≠ 0 := by
      by_contra! h
      have hw := parallel_link hnx h
      rw [hm,show E.symm x = a from E.symm_apply_apply _,show a.val = A from rfl,hy] at hw
      exact hv hw
    let p : MvPolynomial (Fin 3) K :=
      X b.1 * matrixVectorPolynomial M b.2 - X b.2 * matrixVectorPolynomial M b.1
    have hp (z : Col K) : eval z p = bracket z (M *ᵥ z) b := by
      simp [p,bracket,matrixVectorPolynomial_eval]
    refine ⟨p,fun h => hb (by rw [← hp,h,map_zero]),?_⟩
    intro η hη Y hY hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hh e)
    change c • η = E ⟨Y,hY⟩ at hc
    by_cases hc0 : c = 0
    · rw [hc0,zero_smul] at hc;exact hc.symm
    have ht := congrArg E.symm hc
    rw [map_smul,LinearEquiv.symm_apply_apply] at ht
    have hy' : c • (M *ᵥ η) = Y *ᵥ y := by
      rw [hm,← smul_mulVec]
      exact congrArg (fun T : S => T.val *ᵥ y) ht
    obtain ⟨d,hd'⟩ := Submodule.mem_span_singleton.mp (hh y)
    have hz : M *ᵥ η = (c⁻¹*d) • η := by
      rw [← smul_smul,hd',← hy',inv_smul_smul₀ hc0]
    exact False.elim (hη (by rw [hp,hz];simp [bracket];ring))
  · obtain ⟨p,hp,hg⟩ := polynomial_open_matrixSubspaceGeneric
      (fun _ : Unit => (1 : Box K)) (fun _ : Unit => F.range)
    refine ⟨p,hp,?_⟩
    intro η hη Y hY hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hh e)
    by_cases hc0 : c = 0
    · rw [hc0,zero_smul] at hc;exact hc.symm
    have hmem : η ∈ F.range := by
      have hh : c • η ∈ F.range := ⟨⟨Y,hY⟩,hc.symm⟩
      simpa [smul_smul,hc0] using F.range.smul_mem c⁻¹ hh
    exact False.elim (hs (fun z => by
      have hz := hg η hη () () (by simpa using hmem) z
      rw [one_mulVec] at hz
      exact hz))

theorem avoid_subspace (hd : finrank K S ≤ 3) (A : Box K) (ha : A ∈ S) (hu : IsUnit A) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, eval η p ≠ 0 → Avoids S η := by
  choose p hp h using avoid_col hd A ha hu
  obtain ⟨q,hq,hh⟩ := polynomial_open_finset p hp
  refine ⟨q,hq,?_⟩
  intro η hη Y hY hy
  ext i j
  have he := h j η (hh η hη j) Y hY hy
  rw [mulVec_single_one] at he
  exact congrFun he i
end R21.W
