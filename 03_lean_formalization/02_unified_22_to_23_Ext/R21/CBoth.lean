import R21.CLeft

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.two_margins (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (t : Fin 10) (b : Fin 3) (hz : ∀ k, Outside (opposite t) k → ∀ d, X k b d = 0) :
    3 * (koszul X).rank +
      finrank K ((triplicate (flat X)).ker.map (readAll X U W J)) +
      finrank K ((reconstruct X U V J).range.map (rowTest K t b)) ≤ 6 * J.card := by
  let a : Three K →ₗ[K] Middle X U J :=
    LinearMap.pi (fun i => (wedgeTwo (weights X (U i))).rangeRestrict.comp (readCopy (W i)))
  let L := reconstruct X U V J
  let T := triplicate (flat X)
  let q := rowTest K t b
  have hf : T = L.comp a := by
    unfold T
    rw [h.flat_sum X hX]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply, ← Finset.sum_attach]
    rfl
  have ha : T.ker.map a ≤ L.ker := by
    rintro _ ⟨v,hv,rfl⟩
    change (L.comp a) v = 0
    rw [← hf]
    exact hv
  let c : Middle X U J →ₗ[K] (J → Fin 10 → K) :=
    LinearMap.pi fun i => (wedgeTwo (weights X (U i))).range.subtype.comp (LinearMap.proj i)
  have hc : (T.ker.map a).map c = T.ker.map (readAll X U W J) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hi : finrank K (T.ker.map (readAll X U W J)) ≤ finrank K L.ker := by
    rw [← hc]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono ha)
  have hl : T.range ≤ L.range ⊓ q.ker := by
    refine le_inf ?_ (rowTest_ker X t b hz)
    rw [hf]
    exact LinearMap.range_comp_le_range _ _
  have hx := Submodule.finrank_mono hl
  have he := (q.domRestrict L.range).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq L.range, Submodule.map_comap_subtype] at he
  have hd := L.finrank_range_add_finrank_ker
  unfold Middle at hd
  rw [Module.finrank_pi_fintype] at hd
  have hb : (∑ i : J, finrank K (wedgeTwo (weights X (U i))).range) ≤ ∑ _i : J, 6 :=
    Finset.sum_le_sum fun i _ => wedgeTwo_bound (weights X (U i))
  have hs : (∑ _i : J, (6 : ℕ)) = 6 * J.card := by simp [Nat.mul_comm]
  have hbudget : finrank K L.range + finrank K (T.ker.map (readAll X U W J)) ≤ 6 * J.card :=
    (Nat.add_le_add_left hi (finrank K L.range)).trans (hd.le.trans (hb.trans_eq hs))
  have hr : 3 * (koszul X).rank ≤ finrank K T.range := by
    unfold T
    rw [triplicate_rank]
    exact Nat.mul_le_mul_left 3 (koszul_rank_le_flat X)
  change 3 * (koszul X).rank + finrank K (T.ker.map (readAll X U W J)) +
    finrank K (L.range.map q) ≤ 6 * J.card
  omega

theorem SliceCover.rank_le_24 (h : SliceCover U V W D J)
    (hc : J.card = 13) (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (s t : Fin 10) (b a : Fin 3)
    (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (hw : ∀ k, Outside (opposite t) k → ∀ d, X k a d = 0)
    (hd : 3 ≤ finrank K (offSpace X s))
    (hp : 2 ≤ finrank K (axisImage X b))
    (hd' : 3 ≤ finrank K (offSpace (fun k => (X k)ᵀ) (opposite t)))
    (hp' : 2 ≤ finrank K (axisImage (fun k => (X k)ᵀ) a)) :
    (koszul X).rank ≤ 24 := by
  have hr := h.right_margin X hX hc s b hz hd hp
  have hl := h.left_margin X hX hc t a hw hd' hp'
  have hb := h.two_margins X hX t a hw
  omega

end R21
