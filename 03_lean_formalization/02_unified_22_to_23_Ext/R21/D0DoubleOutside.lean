import R21.D0SplitTrue

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem two_kernel_words [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4) :
    (∃ w ∈ p.spaceE e, p.parameter e w ≠ 0 ∧ ∀ i : p.J, i.val ∉ p.ZY → w i = 0) ∧
    (∃ w ∈ p.spaceG e, p.parameterV e w ≠ 0 ∧ ∀ i : p.J, i.val ∉ p.ZX → w i = 0) := by
  classical
  have hd' : 2 ≤ (p.ZX ∩ p.ZY).ncard := by rw [p.count_dark,hd]; decide
  have hr := p.four_kernel e len hY hd' cap allY
  have hr' := p.swap.four_kernel (p.dualFrame e) len (by rw [p.swap_Y,hX])
    (by rw [p.swap_X,p.swap_Y,Set.inter_comm];exact hd') (dual_planes cap) allY
  rw [p.swap_Y] at hr'
  have hole := p.swap.hole_DX (by rw [p.swap_X,p.swap_Y,Set.inter_comm];exact hd')
  rw [p.swap_Y] at hole
  have hne : p.onSet e p.ZY ≠ ⊥ := by intro h;rw [h,finrank_bot] at hr;omega
  have hne' : p.swap.onSet (p.dualFrame e) p.ZX ≠ ⊥ := by intro h;rw [h,finrank_bot] at hr';omega
  obtain ⟨w,hw,hw0⟩ := (p.onSet e p.ZY).ne_bot_iff.mp hne
  obtain ⟨z,hz,hz0⟩ := (p.swap.onSet (p.dualFrame e) p.ZX).ne_bot_iff.mp hne'
  obtain ⟨hw1,hw2⟩ := mem_coordinateSection.mp hw
  have hn : p.parameter e w ≠ 0 := fun h => hw0 (congrArg Subtype.val
    (p.pure_supported e len _ hY.le (p.hole_DX hd') ⟨w,hw⟩ h))
  have hn' : p.swap.parameter (p.dualFrame e) z ≠ 0 := fun h => hz0 (congrArg Subtype.val
    (p.swap.pure_supported _ len _ hX.le hole ⟨z,hz⟩ h))
  rw [← p.switch_onto e] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨hv1,hv2⟩ := mem_coordinateSection.mp hv
  rw [(p.dual_parameters e hw1 hv1).2] at hn'
  exact ⟨⟨w,hw1,hn,hw2⟩,⟨v,hv1,hn',hv2⟩⟩

theorem no_P_true [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    ¬ p.Pspace e x ≤ p.trueR x y := by
  classical
  intro h
  obtain ⟨⟨w,hw,hn,hw0⟩,⟨v,hv,hv',hv0⟩⟩ := p.two_kernel_words e len allY cap hd hX hY
  have hs (u) (hu : u ∈ p.spaceE e) (i : p.J) (hi : i.val ∉ p.ZY) (hi' : i.val ∈ p.ZX) :
      u i = 0 := by
    have hh : p.normXY x y (u * p.readV p.r y) ∈ p.trueR x y := by
      rw [p.norm_factor,p.normY_unit y hy,mul_one]
      exact h ⟨u,hu,rfl⟩
    have ht := p.lift_unique e len allY cap hd hY x y hx hy _ (p.vanish_product e _ hu) hh
    have hai : i ∈ p.activeY := Classical.byContradiction fun h' => hi ⟨i.property,p.invisible h'⟩
    have hni : i ∉ p.joint := by
      rintro ⟨⟨a,ha⟩,_⟩
      exact ha (hi'.2 a)
    exact (mul_eq_zero.mp ((mem_coordinateSection.mp ht).2 i hni)).resolve_right (hy _ hai)
  have hl : 5 ≤ finrank K (Submodule.span K (d.W '' p.ZY)) := by
    apply cross_five _ hn hv'
    · intro z
      rw [← p.outputE e hw z]
      change (∑ i : p.J, (w i * p.readV e.τ z i) • d.W i.val) ∈ _
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val ∈ p.ZY
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,hi,rfl⟩)
      · rw [hw0 i hi,zero_mul,zero_smul]
        exact Submodule.zero_mem _
    · intro z
      have hu : p.readULin e.t z ∈ p.spaceE e := Submodule.mem_sup_right ⟨z,rfl⟩
      have he := p.combine e hu hv
      rw [p.parameter_T] at he
      rw [← he]
      change (∑ i : p.J, (p.readULin e.t z i * v i) • d.W i.val) ∈ _
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val ∈ p.ZY
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,hi,rfl⟩)
      · by_cases h' : i.val ∈ p.ZX
        · rw [hs _ hu i hi h',zero_mul,zero_smul]
          exact Submodule.zero_mem _
        · rw [hv0 i h',mul_zero,zero_smul]
          exact Submodule.zero_mem _
  exact (by decide : ¬(5 : ℕ) ≤ 4)
    (hl.trans ((d.rotate.rotate.finrank_span_coefficients_le_ncard p.ZY).trans hY.le))

end Kernel21.D0.Pair