import R21.Clean

set_option autoImplicit false
open Module Matrix
open scoped Classical
namespace R21.Outside

theorem rank_two_from_error {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (D : E →ₗ[K] Vec K) (r : Vec K)
    (h : ∀ y : Vec K, ∃ (x : E) (t : K), y = D x + t • r) :
    2 ≤ finrank K E := by
  let F := D.coprod ((LinearMap.id : K →ₗ[K] K).smulRight r)
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x,t,he⟩ := h y
    exact ⟨(x,t),he.symm⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_prod,finrank_self] at hle
  omega

theorem saturated_error {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (D₁ D₂ : E →ₗ[K] Vec K)
    (r₁ r₂ : Vec K) (m : K) (f g : Vec K →ₗ[K] K) (hg : g ≠ 0)
    (ha : ∀ y : Vec K, ∃ x : E, y = D₂ x + (m * f y) • r₂)
    (hb : ∀ y : Vec K, ∃ x : E, D₁ x = (m * g y) • r₁)
    (hc : ∀ y : Vec K, ∃ (x : E) (t : K), y = D₁ x + t • r₁) :
    3 ≤ finrank K E := by
  by_cases hm : m = 0
  · have hs : Function.Surjective D₂ := by
      intro y
      obtain ⟨x,hx⟩ := ha y
      exact ⟨x,by simpa [hm] using hx.symm⟩
    have hle := LinearMap.finrank_le_finrank_of_surjective hs
    rwa [finrank_fintype_fun_eq_card,Fintype.card_fin] at hle
  obtain ⟨y,hy⟩ : ∃ y, g y ≠ 0 := by
    by_contra! h
    exact hg (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hb y
  have hs : Function.Surjective D₁ := by
    intro z
    obtain ⟨w,t,hw⟩ := hc z
    refine ⟨w + (t * (m * g y)⁻¹) • x, ?_⟩
    rw [map_add,map_smul,hx,smul_smul,mul_assoc t,inv_mul_cancel₀ (mul_ne_zero hm hy),
      mul_one,← hw]
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rwa [finrank_fintype_fun_eq_card,Fintype.card_fin] at hle

theorem localized_profile {K D E : Type*} [Field K] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (z o : D →ₗ[K] (K × K)) (ev : E →ₗ[K] Vec K)
    (hev : ev ≠ 0) (hd : finrank K E ≤ 4)
    (hon : ∀ d, z d ≠ 0 → Function.Surjective ev)
    (hoff : ∀ d, d ≠ 0 → z d = 0 →
      o d ≠ 0 ∧ ∃ (T : ev.ker →ₗ[K] Vec K) (r : Vec K),
        ∀ y : Vec K, ∃ (x : ev.ker) (t : K), y = T x + t • r) :
    finrank K D ≤ 2 ∧ (0 < finrank K D → 3 ≤ finrank K E) ∧
    ((z = 0 ∧ Function.Injective o) ∨ (Function.Surjective ev ∧ Function.Injective z)) := by
  have hp : 0 < finrank K ev.range := by
    have hne : ev.range ≠ ⊥ := fun h => hev (LinearMap.range_eq_bot.mp h)
    exact (Nat.zero_le _).trans_lt
      (Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne))
  have hker (d : D) (hne : d ≠ 0) (hz : z d = 0) : 2 ≤ finrank K ev.ker := by
    obtain ⟨T,r,h⟩ := (hoff d hne hz).2
    exact rank_two_from_error T r h
  have hn := ev.finrank_range_add_finrank_ker
  have hd2 : finrank K (K × K) = 2 := by rw [finrank_prod,finrank_self]
  by_cases hz : z = 0
  · have hi : Function.Injective o := by
      intro c d he
      by_contra h
      exact (hoff (c-d) (sub_ne_zero.mpr h) (by rw [hz]; rfl)).1
        (by rw [map_sub,he,sub_self])
    refine ⟨(LinearMap.finrank_le_finrank_of_injective hi).trans hd2.le,?_,Or.inl ⟨hz,hi⟩⟩
    intro hpos
    let : Nontrivial D := finrank_pos_iff.mp hpos
    obtain ⟨d,hne⟩ := exists_ne (0 : D)
    have := hker d hne (by rw [hz]; rfl)
    omega
  · obtain ⟨d,hz'⟩ : ∃ d, z d ≠ 0 := by
      by_contra! h
      exact hz (LinearMap.ext h)
    have hs := hon d hz'
    have he : finrank K ev.range = 3 := by
      rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin]
    have hi : Function.Injective z := by
      intro c d' h
      by_contra hne
      have := hker (c-d') (sub_ne_zero.mpr hne) (by rw [map_sub,h,sub_self])
      omega
    exact ⟨(LinearMap.finrank_le_finrank_of_injective hi).trans hd2.le,
      fun _ => by omega,Or.inr ⟨hs,hi⟩⟩

theorem pair_read_six {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (r s : E →ₗ[K] Vec K)
    (h : ∀ y z, ∃ c, r c = y ∧ s c = z) : 6 ≤ finrank K E := by
  have hs : Function.Surjective (r.prod s) := by
    rintro ⟨y,z⟩
    obtain ⟨c,hc,hc'⟩ := h y z
    exact ⟨c,Prod.ext hc hc'⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_prod, finrank_fintype_fun_eq_card,Fintype.card_fin] at hle
  exact hle

#print axioms localized_profile
#print axioms saturated_error
#print axioms pair_read_six
end R21.Outside
