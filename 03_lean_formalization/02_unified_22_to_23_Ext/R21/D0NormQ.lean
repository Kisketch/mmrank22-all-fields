import R21.D0Norm

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem switch_onto (S : Set I) :
    (coordinateSection K (p.spaceG e) {i : p.J | i.val ∈ S}).map p.switchWord =
      p.swap.onSet (p.dualFrame e) S := by
  classical
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hw
    exact mem_coordinateSection.mpr ⟨p.switch_G e hm, fun j hj => hz (p.fromSwap j) hj⟩
  · intro v hv
    obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hv
    obtain ⟨u, hu⟩ := p.swap.expandE (p.dualFrame e) hm
    let a := p.swap.parameter (p.dualFrame e) v
    let w := p.readV p.r u + p.readV e.τ a
    have hw : p.switchWord w = v := by
      unfold w
      rw [map_add, p.flip_V, p.flip_V]
      exact hu.symm
    refine ⟨w, mem_coordinateSection.mpr ⟨?_, ?_⟩, hw⟩
    · exact Submodule.mem_sup.mpr ⟨_, ⟨u, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    · intro i hi
      let j : p.swap.J := ⟨i.val, p.swap_J.symm ▸ i.property⟩
      have h := hz j hi
      rw [← hw] at h
      exact h

theorem G_section :
    finrank K (coordinateSection K (p.spaceG e) p.jointᶜ) =
    finrank K (p.swap.onSet (p.dualFrame e) (p.ZX ∪ p.ZY)) := by
  classical
  rw [← p.switch_onto, p.joint_preimage]
  exact (Submodule.equivMapOfInjective p.switchWord p.switch_inj _).finrank_eq

theorem Q_dim [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (y : Vec K) (hy : p.sees y) : finrank K (p.Qspace e y) + p.ZX.ncard = 8 := by
  classical
  have hX : p.ZX.ncard ≤ 4 := by
    rw [← p.swap_Y, p.swap.count_Y]
    exact p.swap.holes_le_four allY
  have h0 := p.count_dark
  have hl := Set.ncard_le_ncard (show p.ZX ∩ p.ZY ⊆ p.ZX from Set.inter_subset_left) (Set.toFinite _)
  have he := norm_dimension p.joint (p.readV p.r y) (fun i hi => hy i hi.2) (p.spaceG e)
  rw [p.G_section, p.rankG e len] at he
  unfold Qspace
  by_cases hx : p.ZX.ncard = 4
  · have hd' := p.union_count hd
    have hu := p.swap.deletion (p.dualFrame e) allY len (p.ZX ∪ p.ZY) (by omega)
    have hb := p.swap.four_kernel (p.dualFrame e) len (by rw [p.swap_Y, hx])
      (by rw [p.swap_X, p.swap_Y, Set.inter_comm, h0, hd]; decide) (dual_planes cap) allY
    rw [p.swap_Y] at hb
    have hsub : p.swap.onSet (p.dualFrame e) p.ZX ≤
        p.swap.onSet (p.dualFrame e) (p.ZX ∪ p.ZY) := by
      intro w hw
      obtain ⟨hm,hz⟩ := mem_coordinateSection.mp hw
      exact mem_coordinateSection.mpr ⟨hm, fun i hi => hz i (fun h => hi (Or.inl h))⟩
    have hm := Submodule.finrank_mono hsub
    omega
  · have hs : p.ZX ⊆ p.ZY := by
      intro i hi
      by_contra h
      have hlt := Set.ncard_lt_ncard (show p.ZX ∩ p.ZY ⊂ p.ZX from
        ⟨Set.inter_subset_left, fun h' => h (h' hi).2⟩) (Set.toFinite _)
      omega
    have hzero : p.swap.onSet (p.dualFrame e) p.ZY = ⊥ := by
      by_contra hn
      have hh : ∃ i ∈ p.ZY, ∀ v, i ∉ p.DY v := by
        obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show p.ZY.ncard ≠ 0 by omega)
        exact ⟨i,hi, fun v h => h.2 (hi.2 v)⟩
      have hm := p.four_kernel e len hY (by omega) cap allY
      apply p.both_witnesses e len p.ZY hY.le (p.hole_DX (by omega)) hh (p.dualFrame e) _ hn
      intro h
      rw [h, finrank_bot] at hm
      omega
    rw [Set.union_eq_right.mpr hs, hzero, finrank_bot] at he
    omega

theorem true_rel_le (x y : Vec K) : p.trueR x y ≤ p.Kspace x y :=
  Submodule.map_mono inf_le_left

theorem true_rel_rank (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.trueR x y) = finrank K (p.rel p.joint) := by
  classical
  have he := norm_dimension p.joint (p.readU p.q x * p.readV p.r y)
    (fun i hi => mul_ne_zero (hx _ hi.1) (hy _ hi.2)) (p.rel p.joint)
  have hz : coordinateSection K (p.rel p.joint) p.jointᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨hm, h1⟩ := mem_coordinateSection.mp hw
    have h2 := (mem_coordinateSection.mp hm).2
    change w = 0
    funext i
    by_cases hi : i ∈ p.joint
    · exact h1 i (by simpa using hi)
    · exact h2 i hi
  rw [hz, finrank_bot, add_zero] at he
  exact he

end Kernel21.D0.Pair