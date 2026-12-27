import R21.D0NormQ

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem live_generators (len : Fintype.card I = 21) (allY : EveryY K I) (hd : p.dark.ncard = 3)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (he : (p.difference e x y).range = p.synth.ker)
    {i : p.J} (hi : i ∈ p.darkᶜ) (hj : i ∉ p.joint) :
    ∃ w ∈ p.synth.ker, w i ≠ 0 ∧ ∀ j ∉ p.joint, j ≠ i → w j = 0 := by
  classical
  by_cases hai : i ∈ p.activeX
  · have hbi : i ∉ p.activeY := fun h => hj ⟨hai,h⟩
    obtain ⟨v,hv⟩ := p.hitX e Set.univ x y hx he (i := i) ⟨Set.mem_univ _,hai,hbi⟩
    refine ⟨_, (p.four e x v).2.1, ?_, ?_⟩
    · simpa [rightCut] using hv
    · intro j hnj hne
      by_cases h : j ∈ p.activeX
      · have hsj : j ∈ p.singleX := ⟨h, fun h' => hnj ⟨h,h'⟩⟩
        have hsi : i ∈ p.singleX := ⟨hai,hbi⟩
        have hc := p.single_add
        have hl := p.holes_le_four allY
        have hle : p.singleX.ncard ≤ 1 := by omega
        exact (hne (((Set.ncard_le_one (Set.toFinite _)).mp hle) j hsj i hsi)).elim
      · have hz : p.readU p.q x j = 0 := Classical.byContradiction (fun h' => h ⟨x, h'⟩)
        rw [Pi.mul_apply, hz, zero_mul]
  · have hbi : i ∈ p.activeY := by
      by_contra h
      exact hi ⟨fun u => Classical.byContradiction (fun h' => hai ⟨u,h'⟩), h⟩
    obtain ⟨u,hu⟩ := p.hitY e Set.univ x y hy he (i := i) ⟨Set.mem_univ _,hbi,hai⟩
    refine ⟨_, (p.four e u y).2.2.1, ?_, ?_⟩
    · simpa [leftCut] using hu
    · intro j hnj hne
      by_cases h : j ∈ p.activeY
      · have hsj : j ∈ p.onlyY Set.univ := ⟨Set.mem_univ _,h, fun h' => hnj ⟨h',h⟩⟩
        have hsi : i ∈ p.onlyY Set.univ := ⟨Set.mem_univ _,hbi,hai⟩
        have hc := (p.single_limits len allY Set.univ).2
        have hle : (p.onlyY Set.univ).ncard ≤ 1 := by omega
        exact (hne (((Set.ncard_le_one (Set.toFinite _)).mp hle) j hsj i hsi)).elim
      · rw [Pi.mul_apply, p.invisible h, mul_zero]

theorem joint_rank_six (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (he : (p.difference e x y).range = p.synth.ker) (hd : p.dark.ncard = 3) :
    finrank K (p.image p.joint) = 6 := by
  classical
  have hz := p.dark_vanish e x y he
  have hl : p.image p.darkᶜ ≤ p.image p.joint := by
    rintro _ ⟨w, hw, rfl⟩
    change (∑ i : p.J, w i • d.W i.val) ∈ _
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ p.darkᶜ
    · apply Submodule.smul_mem
      by_cases hj : i ∈ p.joint
      · exact p.memImage p.joint i hj
      obtain ⟨z, hk, hne, h0⟩ := p.live_generators e len allY hd x y hx hy he hi hj
      let w' := (Pi.single i (1 : K) : p.J → K)
      have hpi : p.synth w' = d.W i.val := by
        change (∑ j : p.J, w' j • d.W j.val) = d.W i.val
        rw [Finset.sum_eq_single i]
        · simp [w']
        · intro j _ hji
          simp [w', Pi.single_eq_of_ne hji]
        · simp
      refine ⟨w' - (z i)⁻¹ • z, mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩, ?_⟩
      · intro j hnj
        by_cases h : j = i
        · subst j
          simp [w', hne]
        · simp [w', Pi.single_eq_of_ne h, h0 j hnj h]
      · rw [map_sub, map_smul, LinearMap.mem_ker.mp hk, smul_zero, sub_zero, hpi]
    · rw [(mem_coordinateSection.mp hw).2 i hi, zero_smul]
      exact Submodule.zero_mem _
  have hsub : p.joint ⊆ p.darkᶜ := fun _ hi h => h.2 hi.2
  have h := p.nondark len hz
  rw [le_antisymm hl (p.block_mono hsub), hd] at h
  omega

theorem true_relations_D4 (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 4) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4) :
    finrank K (p.trueR x y) + p.ZX.ncard = 8 := by
  have h := p.card_rel p.joint
  rw [p.joint_rank_six e len allY x y hx hy ((p.match_rank e len x y).2 hm) hd] at h
  change 6 + finrank K (p.rel p.joint) = p.joint.ncard at h
  rw [p.true_rel_rank x y hx hy]
  have hc := p.joint_size len hd hY
  omega

end Kernel21.D0.Pair