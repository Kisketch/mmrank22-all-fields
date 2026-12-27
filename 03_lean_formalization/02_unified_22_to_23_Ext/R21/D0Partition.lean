import R21.D0Loss

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def closedY (a b : Vec K) (T : Set p.J) := T ⊆ p.activeY ∧
  ∀ i ∈ T, p.groupY a b (p.ratio b a i) ⊆ T

theorem drop_group (a b : Vec K) (T : Set p.J) (ht : p.closedY a b T) (c : K) :
    p.closedY a b (T \ p.groupY a b c) := by
  refine ⟨fun _ hi => ht.1 hi.1, ?_⟩
  intro i hi j hj
  refine ⟨ht.2 i hi.1 hj, ?_⟩
  intro h
  exact hi.2 ⟨ht.1 hi.1, (show p.ratio b a j = p.ratio b a i from hj.2).symm.trans h.2⟩

theorem partition_bound (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (h : p.faithful e) (a : Vec K) (ha : p.sees a) (b : Vec K)
    (T : Set p.J) (ht : p.closedY a b T)
    (small : ∀ i ∈ T, let s := p.groupY a b (p.ratio b a i)
      2 * s.ncard ≤ 3 * finrank K (p.image s)) :
    2 * T.ncard ≤ 3 * finrank K (p.image T) := by
  classical
  by_cases hn : T.Nonempty
  · obtain ⟨i, hi⟩ := hn
    let c := p.ratio b a i
    let s := p.groupY a b c
    have sub : s ⊆ T := ht.2 i hi
    have pos : 0 < s.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨i, ht.1 hi, rfl⟩
    have hc : (T \ s).ncard + s.ncard = T.ncard :=
      by rw [Set.ncard_sdiff sub, Nat.sub_add_cancel (Set.ncard_le_ncard sub (Set.toFinite _))]
    have hlt : (T \ s).ncard < T.ncard := by omega
    have hrec := partition_bound len holes h a ha b (T \ s) (p.drop_group a b T ht c)
      (fun j hj => small j hj.1)
    have hd : Disjoint (p.image s) (p.image (T \ s)) := by
      apply (p.group_disjoint e len holes h a ha b c).mono_right
      apply p.block_mono
      intro j hj
      exact ⟨ht.1 hj.1, fun h' => hj.2 ⟨ht.1 hj.1, h'⟩⟩
    have hu := Submodule.finrank_sup_add_finrank_inf_eq (p.image s) (p.image (T \ s))
    rw [hd.eq_bot, finrank_bot, add_zero] at hu
    have hl : finrank K (p.image s) + finrank K (p.image (T \ s)) ≤ finrank K (p.image T) :=
      hu.ge.trans (Submodule.finrank_mono (sup_le (p.block_mono sub) (p.block_mono Set.diff_subset)))
    have hs : 2 * s.ncard ≤ 3 * finrank K (p.image s) := small i hi
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    omega
termination_by T.ncard

def heavy (a b : Vec K) (c : K) :=
  (p.groupY a b c).ncard = 4 ∧ finrank K (p.image (p.groupY a b c)) = 2 ∧
    finrank K (p.motion e (p.groupY a b c)).ker = 1

theorem find_heavy (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (dark2 : 2 ≤ p.dark.ncard) (h : p.faithful e) (cap : WPlanes d) (allY : EveryY K I)
    (a : Vec K) (ha : p.sees a) (b : Vec K) (hb : p.directions a b)
    (T : Set p.J) (ht : p.closedY a b T) (big : 3 * finrank K (p.image T) < 2 * T.ncard) :
    ∃ c, p.groupY a b c ⊆ T ∧ p.heavy e a b c := by
  by_contra hn
  apply Nat.not_le_of_gt big
  apply p.partition_bound e len holes h a ha b T ht
  intro i hi
  exact (p.group_size e len holes dark2 h cap allY a ha b hb _).resolve_right
    (fun he => hn ⟨_, ht.2 i hi, he⟩)

theorem two_heavy (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (dark2 : 2 ≤ p.dark.ncard) (h : p.faithful e) (cap : WPlanes d) (allY : EveryY K I)
    (a : Vec K) (ha : p.sees a) (b : Vec K) (hb : p.directions a b) :
    ∃ c f, Disjoint (p.groupY a b c) (p.groupY a b f) ∧ p.heavy e a b c ∧ p.heavy e a b f := by
  classical
  have hc := p.activeY.ncard_add_ncard_compl
  rw [holes, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hc
  have ht : p.closedY a b p.activeY := ⟨le_rfl, fun _ _ => Set.inter_subset_left⟩
  have hr := (p.faithful_ranks e len holes h a ha).2
  obtain ⟨c, _, h1⟩ := p.find_heavy e len holes dark2 h cap allY a ha b hb _ ht (by omega)
  have hd : p.activeY \ p.groupY a b c = p.restY a b c := by
    ext i
    simp [groupY, restY]
  have ht' := p.drop_group a b p.activeY ht c
  rw [hd] at ht'
  have hu := p.group_budget e len holes h a ha b c
  have hv := p.group_count len holes a b c
  have h2 := h1.1
  have h3 := h1.2.1
  obtain ⟨f, hf, h4⟩ := p.find_heavy e len holes dark2 h cap allY a ha b hb _ ht' (by omega)
  exact ⟨c, f, Set.disjoint_left.mpr fun i hi hj => (hf hj).2 hi.2, h1, h4⟩

end Kernel21.D0.Pair