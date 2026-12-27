import R21.CInvariant

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

theorem rank_one_hits (A : Mat K) (hr : A.rank ≤ 1) (G : Submodule K ((Fin 3 → K)))
    (x : (Fin 3 → K)) (hm : A *ᵥ x ∈ G) (hn : A *ᵥ x ≠ 0) : A.mulVecLin.range ≤ G := by
  have he : (K ∙ (A *ᵥ x)) ≤ A.mulVecLin.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩
  have hdim := Submodule.finrank_mono he
  rw [finrank_span_singleton hn,Matrix.finrank_range_mulVecLin] at hdim
  have eq := Submodule.eq_of_le_of_finrank_eq he (by
    rw [finrank_span_singleton hn, Matrix.finrank_range_mulVecLin]
    omega)
  rw [← eq]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr hm

theorem cross_sends (P : (Mat K)ˣ) (A B : Mat K) (hr : (crossDiff P A B).rank ≤ 1) :
    sends B A.mulVecLin.ker (A.mulVecLin.ker.map (P : Mat K).mulVecLin) ∨
    sends B (A.mulVecLin.range.map (↑P⁻¹ : Mat K).mulVecLin) A.mulVecLin.range := by
  by_cases h : sends B A.mulVecLin.ker (A.mulVecLin.ker.map (P : Mat K).mulVecLin)
  · exact Or.inl h
  right
  unfold sends at h
  push Not at h
  obtain ⟨x,hx,hb⟩ := h
  change A *ᵥ x = 0 at hx
  have hcalc (z : (Fin 3 → K)) : crossDiff P A B *ᵥ z =
      A *ᵥ ((↑P⁻¹ : Mat K) *ᵥ (B *ᵥ z)) - B *ᵥ ((↑P⁻¹ : Mat K) *ᵥ (A *ᵥ z)) := by
    simp only [crossDiff, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have he : crossDiff P A B *ᵥ x = A *ᵥ ((↑P⁻¹ : Mat K) *ᵥ (B *ᵥ x)) := by
    rw [hcalc,hx,Matrix.mulVec_zero,Matrix.mulVec_zero,sub_zero]
  have hn : crossDiff P A B *ᵥ x ≠ 0 := by
    rw [he]
    intro hz
    apply hb
    refine ⟨(↑P⁻¹ : Mat K) *ᵥ (B *ᵥ x),hz,?_⟩
    change (P : Mat K) *ᵥ ((↑P⁻¹ : Mat K) *ᵥ (B *ᵥ x)) = _
    rw [Matrix.mulVec_mulVec,Units.mul_inv, Matrix.one_mulVec]
  have hu := rank_one_hits _ hr A.mulVecLin.range x ⟨_,he.symm⟩ hn
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  have hy : crossDiff P A B *ᵥ y ∈ A.mulVecLin.range := hu ⟨y,rfl⟩
  rw [hcalc] at hy
  have hm : A *ᵥ ((↑P⁻¹ : Mat K) *ᵥ (B *ᵥ y)) ∈ A.mulVecLin.range := ⟨_,rfl⟩
  have := A.mulVecLin.range.sub_mem hm hy
  rw [sub_sub_cancel] at this
  exact this

theorem small_cross_read (T : Submodule K (Mat K)) (hd : finrank K T = 4)
    (P : (Mat K)ˣ) (hp : (P : Mat K) ∈ T)
    (hr : ∀ A ∈ T, ∀ B ∈ T, (crossDiff P A B).rank ≤ 1) :
    OneRead T ∨ OneRead (transposeSpace T) := by
  let v : (Fin 3 → K) := Pi.single 0 1
  have hv : v ≠ 0 := by simp [v]
  let f := evalOn T v
  have hf := f.finrank_range_add_finrank_ker
  have hi := f.range.finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hi
  have hk : f.ker ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at hf
    omega
  obtain ⟨z,hz,hne⟩ := f.ker.ne_bot_iff.mp hk
  let A := z.val
  have hA : A ∈ T := z.property
  have hAn : A ≠ 0 := fun h => hne (Subtype.ext h)
  have hkn : A.mulVecLin.ker ≠ ⊥ := A.mulVecLin.ker.ne_bot_iff.mpr ⟨v,hz,hv⟩
  have hrn : A.mulVecLin.range ≠ ⊥ := by
    intro he
    apply hAn
    have hzero := LinearMap.range_eq_bot.mp he
    ext i j
    have hh := congrArg (fun u : ((Fin 3 → K)) →ₗ[K] ((Fin 3 → K)) => u (Pi.single j 1) i) hzero
    simpa [Matrix.mulVecLin_apply] using hh
  have hkp : 1 ≤ finrank K A.mulVecLin.ker := by
    have : finrank K A.mulVecLin.ker ≠ 0 := fun h => hkn (Submodule.finrank_eq_zero.mp h)
    omega
  have hrp : 1 ≤ finrank K A.mulVecLin.range := by
    have : finrank K A.mulVecLin.range ≠ 0 := fun h => hrn (Submodule.finrank_eq_zero.mp h)
    omega
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  rcases sends_union T _ _ _ _ (fun B hb => cross_sends P A B (hr A hA B hb)) with h|h
  · exact sends_read hd P hp hkp
      (Submodule.equivMapOfInjective _ (unit_injective P) _).finrank_eq (by omega) h
  · have he := (Submodule.equivMapOfInjective _ (unit_injective P⁻¹) A.mulVecLin.range).finrank_eq
    exact sends_read hd P hp (hrp.trans_eq he) he.symm (by rw [← he]; omega) h

end R21
