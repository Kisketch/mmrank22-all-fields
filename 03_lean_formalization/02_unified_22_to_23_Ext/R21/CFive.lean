import R21.CBlockPlus

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def FourLower (D : Submodule K (Mat K)) : Prop :=
  ∀ T : Submodule K (Mat K), T ≤ D → finrank K T = 4 → ¬CornerFour T →
    ∀ (U V W : Terms K) (S : Finset (Fin 21)), SliceCover U V W T S → 12 ≤ S.card

theorem SliceCover.five_lower (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (h4 : FourLower D) : 13 ≤ J.card := by
  classical
  have hne : D ≠ ⊥ := by intro hz; rw [hz,finrank_bot] at hd; contradiction
  obtain ⟨X,hX,hx⟩ := D.ne_bot_iff.mp hne
  have ha : ∃ i ∈ J, trace (U i * X) ≠ 0 := by
    by_contra! hn
    have he := h X hX 1
    rw [one_mul,Finset.sum_eq_zero (fun i hi => by rw [hn i hi,zero_mul,zero_smul])] at he
    exact hx he
  obtain ⟨i,hi,hn⟩ := ha
  obtain ⟨F,hf,hk,hz,hc⟩ := h.cut i
  have hlt : F < D := lt_of_le_of_ne hf (by
    intro he
    exact hn (hz X (he.symm ▸ hX)))
  have hs := Submodule.finrank_lt_finrank_of_lt hlt
  have hdim : finrank K F = 4 := by omega
  by_cases hb : CornerFour F
  · have := h.contains_corner (by omega) F hf hb
    omega
  · have hh := h4 F hf hdim hb U V W _ hc
    rw [Finset.card_erase_of_mem hi] at hh
    omega

theorem SliceCover.read_exclusion (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (h4 : FourLower D)
    (T : Submodule K (Mat K)) (ht : T ≤ D) (hT : finrank K T = 4)
    (v : Fin 3 → K) (hz : ∀ A ∈ T, A *ᵥ v = 0) (P : Mat K) (hp : P ∈ D) (hn : P *ᵥ v ≠ 0) :
    14 ≤ J.card := by
  by_cases hc : CornerFour T
  · exact h.contains_corner hd.ge T ht hc
  obtain ⟨S,Z,_,hs,hc'⟩ := h.strip_three T ht v hz P hp hn
  have hh := h4 T ht hT hc U V Z _ hc'
  omega

theorem Exact21.four_le_eight (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (h4 : FourLower (sliceSpace E))
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 8 := by
  have he := dim_sliceSpace E
  have hu := (h.cover_compl E I hi).five_lower (by omega) h4
  rw [Finset.card_compl,Fintype.card_fin] at hu
  omega

end R21
