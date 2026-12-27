import R21.D0Little

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem complementary_piece (a b : Vec K) (c : K) (hs : p.piece (p.groupY a b c)) :
    p.piece (p.restY a b c) := by
  classical
  refine ⟨Set.inter_subset_left, ?_⟩
  intro z hz
  have he : coordinateProjection K (p.restY a b c) z =
      coordinateProjection K (p.groupY a b c)ᶜ z := by
    ext i
    by_cases hi : i ∈ p.activeY
    · by_cases hr : p.ratio b a i = c <;> simp [groupY, restY, hi, hr]
    · simp [groupY, restY, hi, (mem_coordinateSection.mp hz).2 i hi]
  rw [he]
  exact coordinateProjection_compl_stable _ _ hs.2 z hz

theorem rest_many (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I) (cap : WPlanes d)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (hr : finrank K p.relationsY = 4) (b : Vec K) (hb : p.directions y b)
    (c : K) (hs : p.piece (p.groupY y b c)) :
    4 ≤ finrank K (p.image (p.restY y b c)) := by
  classical
  have hu := p.dir_diff hb c
  have ht := p.avoids y hy b c
  have hl := p.image_lower _ _ hu ht
  by_contra hn
  have hh := p.rest_small cap _ hu _ ht (by omega)
  have h1 : finrank K (p.image (p.restY y b c)) + finrank K (p.rel (p.restY y b c)) =
      (p.restY y b c).ncard := p.card_rel _
  have he := (p.match_rank e len x y).2 (p.delta_two_dimensions e len allY x y hx hy hd).1
  have hs' := p.complementary_piece _ _ _ hs
  have hne := Set.nonempty_of_ncard_ne_zero (show (p.restY y b c).ncard ≠ 0 by omega)
  have hp := p.rel_pos e y hy ⟨x, he⟩ hs' hne
  have h2 := (p.little_equal e len allY x y hx hy hd hr hs' (by omega) (by omega)).1
  omega

theorem y_cost (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I) (cap : WPlanes d)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (h4 : p.ZY.ncard = 4) (hr : finrank K p.relationsY = 4)
    (hu : finrank K (p.image p.activeY) = 7) (b : Vec K) (hb : p.directions y b)
    (c : K) (hn : (p.groupY y b c).Nonempty) :
    let s := p.groupY y b c
    p.piece s ∧ ((2 * finrank K (p.image s) ≤ 3 * finrank K (p.rel s)) ∨
      (s.ncard = 3 ∧ finrank K (p.image s) = 2 ∧ finrank K (p.rel s) = 1)) := by
  classical
  intro s
  have hp : p.piece s := p.level_piece e len hd h4 hr y hy b c
  refine ⟨hp, ?_⟩
  have hrest := p.rest_many e len allY cap x y hx hy hd hr b hb c hp
  have he : p.activeY \ s = p.restY y b c := by ext; simp [s, groupY, restY]
  have hh := (p.remove_rank hp (Set.Subset.refl p.activeY) hp.1).1
  rw [hu, he] at hh
  obtain ⟨h1, h2⟩ := p.group_min e len allY hd h4 hr x y hx hy b hb c hn
  change 2 ≤ finrank K (p.image s) at h1
  change 1 ≤ finrank K (p.rel s) at h2
  have hc : finrank K (p.image s) + finrank K (p.rel s) = s.ncard := p.card_rel s
  by_cases hl : finrank K (p.rel s) = 1
  · exact Or.inr ⟨(p.little_equal e len allY x y hx hy hd hr hp hl (by omega)).1, by
      have := (p.little_equal e len allY x y hx hy hd hr hp hl (by omega)).2.1
      exact this, hl⟩
  · left
    omega

def little (s : Set p.J) : Prop :=
  p.piece s ∧ s.ncard = 3 ∧ finrank K (p.image s) = 2 ∧ finrank K (p.rel s) = 1

theorem find_little (a b : Vec K)
    (cost : ∀ c, (p.groupY a b c).Nonempty →
      let s := p.groupY a b c
      p.piece s ∧ ((2 * finrank K (p.image s) ≤ 3 * finrank K (p.rel s)) ∨
        (s.ncard = 3 ∧ finrank K (p.image s) = 2 ∧ finrank K (p.rel s) = 1)))
    (T : Set p.J) (ht : p.closedY a b T)
    (hbig : 3 * finrank K (p.rel T) < 2 * finrank K (p.image T)) :
    ∃ c, p.groupY a b c ⊆ T ∧ p.little (p.groupY a b c) := by
  classical
  have h0 := p.image_le T
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (show T.ncard ≠ 0 by omega)
  let s := p.groupY a b (p.ratio b a i)
  have hsub : s ⊆ T := ht.2 i hi
  have hsn : s.Nonempty := ⟨i, ht.1 hi, rfl⟩
  have hp : 0 < s.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hsn
  have hc : (T \ s).ncard + s.ncard = T.ncard := by
    rw [Set.ncard_sdiff hsub, Nat.sub_add_cancel (Set.ncard_le_ncard hsub (Set.toFinite _))]
  have hlt : (T \ s).ncard < T.ncard := by omega
  obtain ⟨hs, h | h⟩ := cost _ hsn
  · change 2 * finrank K (p.image s) ≤ 3 * finrank K (p.rel s) at h
    obtain ⟨hh, he⟩ := p.remove_rank (show p.piece s from hs) ht.1 hsub
    obtain ⟨c, hc', hl⟩ := find_little a b cost (T \ s) (p.drop_group a b T ht _) (by omega)
    exact ⟨c, fun _ h' => (hc' h').1, hl⟩
  · exact ⟨_, hsub, hs, h⟩
termination_by T.ncard

end Kernel21.D0.Pair