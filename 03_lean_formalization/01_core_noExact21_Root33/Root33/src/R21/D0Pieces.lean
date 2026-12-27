import R21.D0YRanks

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def piece (s : Set p.J) : Prop := s ⊆ p.activeY ∧
  ∀ z ∈ p.relationsY, coordinateProjection K s z ∈ p.relationsY

theorem level_piece (e : p.Frame) (len : Fintype.card I = 21) (hd : p.dark.ncard = 2)
    (h4 : p.ZY.ncard = 4) (hr : finrank K p.relationsY = 4)
    (a : Vec K) (ha : p.sees a) (b : Vec K) (c : K) : p.piece (p.groupY a b c) := by
  classical
  refine ⟨Set.inter_subset_left, ?_⟩
  intro w hw
  have he : coordinateProjection K (p.groupY a b c) w =
      coordinateProjection K {i | p.ratio b a i = c} w := by
    ext i
    by_cases hi : i ∈ p.activeY
    · by_cases h : p.ratio b a i = c <;> simp [groupY, hi, h]
    · have hz := (mem_coordinateSection.mp hw).2 i hi
      by_cases h : p.ratio b a i = c <;> simp [groupY, hi, hz, h]
  rw [he]
  exact fiber_stable _ _ (p.moving_groups e len hd h4 hr a ha b) _ _ hw

theorem split_rank {s t : Set p.J} (hs : p.piece s) (ht : t ⊆ p.activeY) (hd : Disjoint s t) :
    finrank K (p.image (s ∪ t)) = finrank K (p.image s) + finrank K (p.image t) := by
  classical
  have hi := p.complementary s t hs.1 ht hd hs.2
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (p.image s) (p.image t)
  rw [hi.eq_bot, finrank_bot, add_zero] at hu
  have hl : p.image s ⊔ p.image t ≤ p.image (s ∪ t) :=
    sup_le (p.block_mono Set.subset_union_left) (p.block_mono Set.subset_union_right)
  exact le_antisymm (p.image_union s t) (hu.ge.trans (Submodule.finrank_mono hl))

theorem remove_rank {s t : Set p.J} (hs : p.piece s) (ht : t ⊆ p.activeY) (hst : s ⊆ t) :
    finrank K (p.image t) = finrank K (p.image s) + finrank K (p.image (t \ s)) ∧
    finrank K (p.rel t) = finrank K (p.rel s) + finrank K (p.rel (t \ s)) := by
  classical
  have hi : Disjoint s (t \ s) := Set.disjoint_left.mpr fun _ h h' => h'.2 h
  have hh := p.split_rank hs (show t \ s ⊆ p.activeY from fun _ h => ht h.1) hi
  have he : s ∪ (t \ s) = t := by rw [Set.union_comm, Set.sdiff_union_of_subset hst]
  have hc := Set.ncard_union_eq hi (Set.toFinite _) (Set.toFinite _)
  rw [he] at hh hc
  have h0 (u : Set p.J) : finrank K (p.image u) + finrank K (p.rel u) = u.ncard := p.card_rel u
  have h1 := h0 t
  have h2 := h0 s
  have h3 := h0 (t \ s)
  exact ⟨hh, by omega⟩

theorem E_cut {s : Set p.J} (hs : p.piece s) (y : Vec K)
    (w : p.J → K) (hw : w ∈ p.spaceE e) :
    coordinateProjection K s (p.readV p.r y * w) ∈ p.rel s :=
  mem_coordinateSection.mpr ⟨(mem_coordinateSection.mp (hs.2 _ (p.relation_product e y w hw))).1,
    fun i hi => by simp [hi]⟩

theorem rel_pos (y : Vec K) (hy : p.sees y)
    (he : ∃ x, (p.difference e x y).range = p.synth.ker)
    {s : Set p.J} (hs : p.piece s) (hn : s.Nonempty) : 1 ≤ finrank K (p.rel s) := by
  classical
  obtain ⟨i, hi⟩ := hn
  by_contra h
  have h0 := Submodule.finrank_eq_zero.mp (show finrank K (p.rel s) = 0 by omega)
  have hz (w : p.J → K) (hw : w ∈ p.spaceE e) : w i = 0 := by
    have hc := p.E_cut e hs y w hw
    rw [h0] at hc
    have hm : coordinateProjection K s (p.readV p.r y * w) = 0 := hc
    have hh := congrFun hm i
    rw [coordinateProjection_apply, Set.indicator_of_mem hi, Pi.mul_apply, Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hy _ (hs.1 hi))
  obtain ⟨x, hx⟩ := he
  apply p.no_blank e i
  · intro z h
    rw [← hx] at h
    obtain ⟨w, rfl⟩ := h
    change w.1.val i * p.readV p.r y i - p.readU p.q x i * w.2.val i = 0
    have hq := hz (p.readU p.q x) (Submodule.mem_sup_left ⟨x, rfl⟩)
    rw [hz _ w.1.property, hq, zero_mul, zero_mul, sub_self]
  · intro u v
    rw [hz (p.readU e.t u) (Submodule.mem_sup_right ⟨u, rfl⟩), zero_mul]

theorem group_min (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 2) (h4 : p.ZY.ncard = 4) (hr : finrank K p.relationsY = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (b : Vec K) (hb : p.directions y b)
    (c : K) (hn : (p.groupY y b c).Nonempty) :
    2 ≤ finrank K (p.image (p.groupY y b c)) ∧ 1 ≤ finrank K (p.rel (p.groupY y b c)) := by
  classical
  have he := (p.match_rank e len x y).2 (p.delta_two_dimensions e len allY x y hx hy hd).1
  have hs := p.level_piece e len hd h4 hr y hy b c
  have hl := p.rel_pos e y hy ⟨x, he⟩ hs hn
  have hc : finrank K (p.image (p.groupY y b c)) + finrank K (p.rel (p.groupY y b c)) =
      (p.groupY y b c).ncard := p.card_rel _
  rw [p.count_Y] at h4
  refine ⟨?_, hl⟩
  by_contra h
  have hle := p.group_pair len h4 allY y hy b hb c (by omega)
  have hz := Submodule.finrank_eq_zero.mp (show finrank K (p.image (p.groupY y b c)) = 0 by omega)
  obtain ⟨i, hi⟩ := hn
  have hm := p.memImage _ _ hi
  rw [hz] at hm
  exact p.active_nonzero allY h4 i hi.1 hm

end Kernel21.D0.Pair