import R21.Stable
import R21.Shear

set_option autoImplicit false

open Matrix
open scoped Classical

namespace R21.Outside

theorem three_labels_of_nonzero_block {K : Type*} [Field K] (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (x y₀ : Vec K)
    (hoff : ∀ k ∉ J, x ᵥ* U k = 0)
    (hon : ∀ k : J, form x (U k) y₀ ≠ 0)
    (hcard : J.card = 14)
    (hplane : ∀ U' V' W' : Terms K, Exact21 U' V' W' →
      14 ≤ (Finset.univ.filter fun k => x ᵥ* U' k ≠ 0).card)
    (hnz : ∀ k, V k ≠ 0) (i : J)
    (hblock : ((synth J V).ker ⊓ Split.supportedOn (Split.stableGroup (alpha J U x y₀) i)) ≠ ⊥) :
    3 ≤ (Split.stableGroup (alpha J U x y₀) i).card := by
  classical
  let a := alpha J U x y₀
  let g := Split.stableGroup a i
  let P := (synth J V).ker ⊓ Split.supportedOn g
  change P ≠ ⊥ at hblock
  change 3 ≤ g.card
  have hnon : ∃ v : J → K, v ∈ P ∧ v ≠ 0 := by
    by_contra! hzero
    exact hblock (le_antisymm (fun v hv => hzero v hv) bot_le)
  obtain ⟨v, hv, hvne⟩ := hnon
  have hj' : ∃ j, v j ≠ 0 := by
    by_contra! hzero
    exact hvne (funext hzero)
  obtain ⟨j, hval⟩ := hj'
  have hj : j ∈ g := by
    by_contra hn
    exact hval (hv.2 j hn)
  let F : J → Mat K := fun k => v k • V k
  have hz : ∑ k ∈ g, F k = 0 := by
    have he : ∑ k ∈ g, F k = ∑ k, F k := by
      apply Finset.sum_subset (Finset.subset_univ g)
      intro k _ hk
      simp only [F, hv.2 k hk, zero_smul]
    rw [he]
    exact LinearMap.mem_ker.mp hv.1
  by_contra hlt
  let s := g.erase j
  have hs : s.card + 1 = g.card := Finset.card_erase_add_one hj
  have hz' : (∑ k ∈ s, F k) + F j = 0 :=
    (Finset.sum_erase_add (s := g) F hj).trans hz
  have hcancel : (v j)⁻¹ * v j = 1 := inv_mul_cancel₀ hval
  by_cases hs0 : s.card = 0
  · have he := Finset.card_eq_zero.mp hs0
    have h0 : v j • V j = 0 := by simpa [he, F] using hz'
    apply hnz j
    have h1 := congrArg (fun M : Mat K => (v j)⁻¹ • M) h0
    simpa only [smul_smul, hcancel, one_smul, smul_zero] using h1
  have hs1 : s.card = 1 := by omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hs1
  have hks : k ∈ s := by simp [hk]
  obtain ⟨hkj, hkg⟩ := Finset.mem_erase.mp hks
  have hα : a j = a k := ((Split.mem_stableGroup a i j).mp hj).trans
    ((Split.mem_stableGroup a i k).mp hkg).symm
  have hsum : v k • V k + v j • V j = 0 := by simpa [hk, F] using hz'
  have hneg : v j • V j = -(v k • V k) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hsum
  have hprop : V j = ((v j)⁻¹ * (-v k)) • V k := by
    have he := congrArg (fun M : Mat K => (v j)⁻¹ • M) hneg
    simpa only [← neg_smul, smul_smul, hcancel, one_smul] using he
  exact no_parallel_V_of_alpha_eq U V W h J x y₀ hoff hon hcard hplane j k
    (Ne.symm hkj) hα _ hprop

#print axioms three_labels_of_nonzero_block
end R21.Outside

