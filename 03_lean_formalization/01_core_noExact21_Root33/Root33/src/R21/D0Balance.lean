import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def exceptional (s : Set p.J) : Prop :=
  ((p.onlyX s).Nonempty ∨ (p.onlyY s).Nonempty) ∧
  ((finrank K (p.rel s) = 2 ∧ (p.both s).ncard = 2 ∧ s.ncard = 5 ∧
    (p.onlyX s = ∅ ∨ p.onlyY s = ∅)) ∨
   (finrank K (p.rel s) = 3 ∧ 4 ≤ (p.both s).ncard ∧ s.ncard = 7 ∧
    ((p.onlyX s).ncard ≤ 1 ∨ (p.onlyY s).ncard ≤ 1)))

def balance (s : Set p.J) : Prop :=
  (p.both s).ncard + 6 * finrank K (p.image s) ≤ 4 * s.ncard ∧
  ((p.both s).ncard + 6 * finrank K (p.image s) = 4 * s.ncard → (p.both p.darkᶜ).ncard ≤ 8 → 6 ∣ (p.both s).ncard)

theorem single_slice (len : Fintype.card I = 21) (allY : EveryY K I)
    (s : Set p.J) (hs : p.stable s) (hs' : s ⊆ p.darkᶜ) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    (hd : p.dark.ncard = 1) (hr : finrank K (p.image s) ≤ 4)
    (hn : (p.both p.darkᶜ).ncard ≤ 8 → (p.both s).ncard ≤ 7) (hne : ¬p.exceptional s) : p.balance s := by
  classical
  have hcard : finrank K (p.image s) + finrank K (p.rel s) = s.ncard := p.card_rel s
  have hc := p.parts s hs'
  obtain ⟨hX, hY⟩ := p.single_limits len allY s
  have hn' : ¬ ((0 < (p.onlyX s).ncard ∨ 0 < (p.onlyY s).ncard) ∧
      ((finrank K (p.rel s) = 2 ∧ (p.both s).ncard = 2 ∧ s.ncard = 5 ∧
        ((p.onlyX s).ncard = 0 ∨ (p.onlyY s).ncard = 0)) ∨
       (finrank K (p.rel s) = 3 ∧ 4 ≤ (p.both s).ncard ∧ s.ncard = 7 ∧
        ((p.onlyX s).ncard ≤ 1 ∨ (p.onlyY s).ncard ≤ 1)))) := by
    intro h
    apply hne
    refine ⟨h.1.imp ((Set.ncard_pos (Set.toFinite _)).mp) ((Set.ncard_pos (Set.toFinite _)).mp), ?_⟩
    rcases h.2 with ⟨hl,hn'',hs'',he'⟩ | h'
    · left
      refine ⟨hl,hn'',hs'', ?_⟩
      rcases he' with h0 | h0
      · left
        exact Set.not_nonempty_iff_eq_empty.mp (fun h1 => ((Set.ncard_pos (Set.toFinite _)).mpr h1).ne' h0)
      · right
        exact Set.not_nonempty_iff_eq_empty.mp (fun h1 => ((Set.ncard_pos (Set.toFinite _)).mpr h1).ne' h0)
    · exact Or.inr h'
  unfold balance
  by_cases hl : finrank K (p.rel s) ≤ 2
  · have h := p.low_shape e s hs x y hx hy he hl
    have h2 := p.common_bound e s hs x y hx hy 2 hl
    have h1 := p.common_bound e s hs x y hx hy 1
    have h0 := p.common_bound e s hs x y hx hy 0
    change 2 * (p.both s).ncard ≤ 6 at h2
    change finrank K (p.rel s) ≤ 1 → 2 * (p.both s).ncard ≤ 2 at h1
    change finrank K (p.rel s) ≤ 0 → 2 * (p.both s).ncard ≤ 0 at h0
    omega
  · have h3 := p.common_bound e s hs x y hx hy 3
    change finrank K (p.rel s) ≤ 3 → 2 * (p.both s).ncard ≤ 12 at h3
    omega

theorem balance_union {s t : Set p.J} (hd : Disjoint s t) (hs : p.balance s)
    (ht : p.balance t) : p.balance (s ∪ t) := by
  classical
  have hb : p.both (s ∪ t) = p.both s ∪ p.both t := Set.union_inter_distrib_right _ _ _
  have hdis : Disjoint (p.both s) (p.both t) := hd.mono Set.inter_subset_left Set.inter_subset_left
  have hu := p.image_union s t
  unfold balance at hs ht ⊢
  rw [hb, Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  constructor
  · omega
  · intro h hn
    exact dvd_add (hs.2 (by omega) hn) (ht.2 (by omega) hn)

theorem all_balance (f : p.J → K) (hc : ∀ c, p.balance (p.inside f c))
    (T : Set p.J) (ht : p.saturated f T) : p.balance T := by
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
    have hrec := all_balance f hc (T \ s) ht'
    have hd : Disjoint (T \ s) s := Set.disjoint_left.mpr fun _ h k => h.2 k
    have h := p.balance_union hd hrec (hc (f i))
    rwa [Set.sdiff_union_of_subset hs] at h
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    have hu := p.image_le ∅
    rw [Set.ncard_empty] at hu
    simp [balance, both, Nat.eq_zero_of_le_zero hu]
termination_by T.ncard

end Kernel21.D0.Pair