import R21.D0Cost

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem image_union (s t : Set p.J) :
    finrank K (p.image (s ∪ t)) ≤ finrank K (p.image s) + finrank K (p.image t) := by
  classical
  have hl : p.image (s ∪ t) ≤ p.image s ⊔ p.image t := by
    rintro _ ⟨w, hw, rfl⟩
    apply p.local_sum
    intro i hi
    by_contra hn
    exact hi ((mem_coordinateSection.mp hw).2 i hn)
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (p.image s) (p.image t)
  exact (Submodule.finrank_mono hl).trans ((Nat.le_add_right _ _).trans ht.le)

def saturated (f : p.J → K) (T : Set p.J) :=
  T ⊆ p.darkᶜ ∧ ∀ i ∈ T, p.inside f (f i) ⊆ T

theorem sum_cost (f : p.J → K) (a b : ℕ)
    (hc : ∀ c, a * finrank K (p.image (p.inside f c)) ≤ b * (p.inside f c).ncard)
    (T : Set p.J) (ht : p.saturated f T) :
    a * finrank K (p.image T) ≤ b * T.ncard := by
  classical
  by_cases hn : T.Nonempty
  · obtain ⟨i, hi⟩ := hn
    let s := p.inside f (f i)
    have hs : s ⊆ T := ht.2 i hi
    have hi' : i ∈ s := ⟨ht.1 hi, rfl⟩
    have hp : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, hi'⟩
    have hcard : (T \ s).ncard + s.ncard = T.ncard := by
      rw [Set.ncard_sdiff hs, Nat.sub_add_cancel (Set.ncard_le_ncard hs (Set.toFinite _))]
    have ht' : p.saturated f (T \ s) := by
      refine ⟨fun j hj => ht.1 hj.1, ?_⟩
      intro j hj k hk
      refine ⟨ht.2 j hj.1 hk, ?_⟩
      intro h
      exact hj.2 ⟨ht.1 hj.1, (show f k = f j from hk.2).symm.trans h.2⟩
    have hlt : (T \ s).ncard < T.ncard := by omega
    have h1 := sum_cost f a b hc (T \ s) ht'
    have h2 : a * finrank K (p.image s) ≤ b * s.ncard := hc (f i)
    have h3 := p.image_union (T \ s) s
    rw [Set.sdiff_union_of_subset hs] at h3
    have h4 := Nat.mul_le_mul_left a h3
    rw [Nat.mul_add] at h4
    exact h4.trans ((Nat.add_le_add h1 h2).trans (by rw [← Nat.mul_add, hcard]))
  · have h0 := p.image_le T
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty] at h0 ⊢
    rw [Nat.eq_zero_of_le_zero h0, Nat.mul_zero, Nat.mul_zero]
termination_by T.ncard

theorem spectral_exclusion (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 2 ∨ p.dark.ncard = 3)
    (hc : finrank K (p.projection e x y).ker = 2)
    (hm : finrank K (p.matching e x y) = 4) : False := by
  classical
  have he := (p.match_rank e len x y).2 hm
  obtain ⟨u, v, f, hn, hf, hg, _, hp⟩ := p.common_spectrum e len allY x y hx hy (by omega) hc hm
  have hz := p.dark_vanish e x y he
  have hb := p.level_bound len allY x y u v f hy (by omega) hn hf hg hz hp
  have hs (c : K) : p.stable (p.inside f c) := by
    intro w hw
    have h : coordinateProjection K (p.inside f c) w =
        coordinateProjection K {i | f i = c} w := by
      ext i
      by_cases hi : i ∈ p.dark
      · by_cases h' : f i = c <;> simp [inside, hi, hz w hw i hi, h']
      · by_cases h' : f i = c <;> simp [inside, hi, h']
    rw [h]
    exact hp c _ hw
  have group (c : K) := p.group_inequality e len allY (p.inside f c) (hs c)
    Set.inter_subset_left x y hx hy he (hb c)
  have ht : p.saturated f p.darkᶜ := ⟨le_rfl, fun _ _ => Set.inter_subset_left⟩
  have hcard := p.dark.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hcard
  have hr := p.nondark len hz
  rcases hd with h2 | h3
  · have h := p.sum_cost f 2 1 (fun c => by rw [one_mul]; exact (group c).1 h2) _ ht
    omega
  · have h := p.sum_cost f 5 2 (fun c => (group c).2 h3) _ ht
    omega

end Kernel21.D0.Pair