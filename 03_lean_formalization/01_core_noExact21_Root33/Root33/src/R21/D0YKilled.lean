import R21.D0FindTwo
import R21.D0RestX
import R21.D0Axis

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem pick_two (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 2) (h4 : p.ZY.ncard = 4)
    (hr : finrank K p.relationsY = 4) (hu : finrank K (p.image p.activeY) = 7) :
    ∃ s t : Set p.J, p.little s ∧ p.little t ∧ Disjoint s t := by
  classical
  obtain ⟨b, hb⟩ := p.dir_exists len (p.count_Y.symm.trans h4) y hy
  have hcost := p.y_cost e len allY cap x y hx hy hd h4 hr hu b hb
  have ht : p.closedY y b p.activeY := ⟨le_rfl, fun _ _ => Set.inter_subset_left⟩
  change finrank K (p.rel p.activeY) = 4 at hr
  obtain ⟨c, hs, hl⟩ := p.find_little y b hcost _ ht (by omega)
  obtain ⟨h1,h2⟩ := p.remove_rank hl.1 (Set.Subset.refl p.activeY) hs
  rw [hl.2.2.1] at h1
  rw [hl.2.2.2] at h2
  obtain ⟨f, hf, hg⟩ := p.find_little y b hcost _ (p.drop_group _ _ _ ht c) (by omega)
  exact ⟨_, _, hl, hg, Set.disjoint_left.mpr fun _ h h' => (hf h').2 h⟩

theorem no_second_line (len : Fintype.card I = 21) (allY : EveryY K I) (cap : WPlanes d)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2)
    (a : Vec K × Vec K) (ha : a ∈ (p.projection e x y).range) (ha' : a.2 ≠ 0)
    (hline : ∀ b ∈ (p.projection e x y).range, b.2 ∈ K ∙ a.2) : False := by
  classical
  have h4 := p.second_line_four e len allY x y hx hy hd a ha ha' hline
  obtain ⟨hu, hr⟩ := p.image_Y_ranks e len allY x y hx hy hd a ha ha' hline
  have hn := p.singleN_range e len allY x y hx hy hd a ha ha' hline
  obtain ⟨s, t, hs, ht, hj⟩ := p.pick_two e len allY cap x y hx hy hd h4 hr hu
  have hb := p.single_add
  rw [← p.count_Y, hd, h4] at hb
  obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero (show p.singleX.ncard ≠ 0 by omega)
  obtain ⟨u, hfree, hz⟩ := p.direction_away i
  have hax {g : Set p.J} (hg : p.little g) :=
    p.one_axis e len allY x y hx hy hd hr hn hg.1 hg.2.2.2 hg.2.1.ge hi u hz
  have hxs := hax hs
  have hxt := hax ht
  have hz' := p.little_axis e hn
    (p.little_equal e len allY x y hx hy hd hr hs.1 hs.2.2.2 hs.2.1.ge).2.2 u hxs
  let U := (p.activeY \ s) \ t
  have hsub : ∀ j, p.readU p.q u j ≠ 0 → j ∈ U := by
    intro j h
    have hY : j ∈ p.activeY := by
      by_contra h'
      exact h (hz' j ⟨⟨u, h⟩, h'⟩)
    exact ⟨⟨hY, fun hj => h (hxs _ hj)⟩, fun hj => h (hxt _ hj)⟩
  have hT : t ⊆ p.activeY \ s := fun j h => ⟨ht.1.1 h, Set.disjoint_left.mp hj.symm h⟩
  have h1 := (p.remove_rank hs.1 (Set.Subset.refl p.activeY) hs.1.1).1
  have h2 := (p.remove_rank ht.1 (show p.activeY \ s ⊆ p.activeY from Set.sdiff_subset) hT).1
  rw [hs.2.2.1, hu] at h1
  rw [ht.2.2.1] at h2
  have hU : finrank K (p.image U) ≤ 3 := by unfold U; omega
  have hcount := p.rest_X cap u hfree U hsub hU
  have hcard := p.activeY.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len, ← p.count_Y, h4] at hcard
  unfold U at hcount
  rw [Set.ncard_sdiff hT, Set.ncard_sdiff hs.1.1, hs.2.1, ht.2.1] at hcount
  omega

end Kernel21.D0.Pair