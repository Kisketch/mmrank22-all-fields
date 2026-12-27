import R21.CAxis

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.exclude_axis (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (hc : J.card = 13) (hr : 26 ≤ (koszul X).rank)
    (s : Fin 10) (b : Fin 3) (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (p : Fin 2 → Fin 3)
    (hpair : ∀ r : Fin 2, ∃ k, ∀ d, X k (p d) b = if d = r then 1 else 0)
    (hfull : ∀ r : Fin 3, ∃ k c, Outside s k ∧ ∀ d, X k d c = if d = r then 1 else 0) :
    False := by
  classical
  let S := J.filter (fun i => ∃ a, W i a b ≠ 0)
  have hs : S ⊆ J := Finset.filter_subset _ _
  have h6 : 2 * 3 ≤ S.card := by
    apply h.block_cost X hX p S hs
    intro r
    obtain ⟨k,hk⟩ := hpair r
    refine ⟨k,b,hk,?_⟩
    intro i hi hn a
    have he : W i a b = 0 := by
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨hi,a,hne⟩)
    rw [he,mul_zero]
  have h9 : 3 * 3 ≤ (J \ S).card := by
    apply h.block_cost X hX id (J \ S) Finset.sdiff_subset
    intro r
    obtain ⟨k,c,hk,he⟩ := hfull r
    refine ⟨k,c,he,?_⟩
    intro i hi hn a
    have hm : i ∈ S := by
      by_contra hnot
      exact hn (Finset.mem_sdiff.mpr ⟨hi,hnot⟩)
    obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hm).2
    have hv := h.outside_vanish X hX hc hr s b hz i hi q k hk
    rw [(mul_eq_zero.mp hv).resolve_right hq,zero_mul]
  rw [Finset.card_sdiff_of_subset hs] at h9
  omega

end R21
