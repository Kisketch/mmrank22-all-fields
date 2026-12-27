import R21.D0DoubleOutside

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem no_Q_true [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    ¬ p.Qspace e y ≤ p.trueR x y := by
  classical
  intro h
  obtain ⟨⟨w,hw,hn,hw0⟩,⟨v,hv,hv',hv0⟩⟩ := p.two_kernel_words e len allY cap hd hX hY
  have hs (u) (hu : u ∈ p.spaceG e) (i : p.J) (hi : i.val ∉ p.ZX) (hi' : i.val ∈ p.ZY) :
      u i = 0 := by
    have hh : p.normXY x y (p.readU p.q x * u) ∈ p.trueR x y := by
      rw [p.norm_factor,p.normX_unit x hx,one_mul]
      exact h ⟨u,hu,rfl⟩
    have ht := p.lift_unique e len allY cap hd hY x y hx hy _ (p.vanish_product_G e _ hu) hh
    have hai : i ∈ p.activeX := by
      by_contra h'
      exact hi ⟨i.property, fun a => Classical.byContradiction (fun hn => h' ⟨a,hn⟩)⟩
    have hni : i ∉ p.joint := by
      rintro ⟨_,⟨a,ha⟩⟩
      exact ha (hi'.2 a)
    exact (mul_eq_zero.mp ((mem_coordinateSection.mp ht).2 i hni)).resolve_left (hx _ hai)
  have hl : 5 ≤ finrank K (Submodule.span K (d.W '' p.ZX)) := by
    apply cross_five _ hn hv'
    · intro z
      rw [← p.outputE e hw z]
      change (∑ i : p.J, (w i * p.readV e.τ z i) • d.W i.val) ∈ _
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val ∈ p.ZX
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,hi,rfl⟩)
      · by_cases h' : i.val ∈ p.ZY
        · have hz := hs (p.readV e.τ z) (Submodule.mem_sup_right ⟨z,rfl⟩) i hi h'
          rw [hz,mul_zero,zero_smul]
          exact Submodule.zero_mem _
        · rw [hw0 i h',zero_mul,zero_smul]
          exact Submodule.zero_mem _
    · intro z
      have hu : p.readULin e.t z ∈ p.spaceE e := Submodule.mem_sup_right ⟨z,rfl⟩
      have he := p.combine e hu hv
      rw [p.parameter_T] at he
      rw [← he]
      change (∑ i : p.J, (p.readULin e.t z i * v i) • d.W i.val) ∈ _
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val ∈ p.ZX
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,hi,rfl⟩)
      · rw [hv0 i hi,mul_zero,zero_smul]
        exact Submodule.zero_mem _
  exact (by decide : ¬(5 : ℕ) ≤ 4)
    (hl.trans ((d.rotate.rotate.finrank_span_coefficients_le_ncard p.ZX).trans hX.le))

theorem true_le_four [Infinite K] (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.trueR x y) ≤ 4 := by
  classical
  let R := p.trueR x y
  let B := p.Kspace x y
  obtain ⟨t,ht,ht'⟩ := IsConcreteLE.not_le_iff_exists.mp (p.no_P_true e len allY cap hd hX hY x y hx hy)
  obtain ⟨n,hn,hn'⟩ := IsConcreteLE.not_le_iff_exists.mp (p.no_Q_true e len allY cap hd hX hY x y hx hy)
  have hh : n ∉ K ∙ t ⊔ R := by
    intro h
    obtain ⟨c,w,hw,he⟩ := expand_one h
    have hz : (-c) • t + n ∈ R := by rw [he,neg_smul,← add_assoc,neg_add_cancel,zero_add];exact hw
    have hs := p.split_true e x y hx hy (p.outside_basis e len allY cap hd hY).2
      ((p.Pspace e x).smul_mem (-c) ht) hn hz
    exact hn' hs.2
  have hle : K ∙ n ⊔ (K ∙ t ⊔ R) ≤ B := by
    have h := p.space_le e x y hx hy
    rw [sup_le_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
      Submodule.span_singleton_le_iff_mem]
    exact ⟨h (Submodule.mem_sup_right hn), h (Submodule.mem_sup_left ht),p.true_rel_le x y⟩
  have hv := Submodule.finrank_mono hle
  rw [add_two_vectors R ht' hh,show finrank K B = 6 from p.K_dim e len allY cap hd hY x y hx hy] at hv
  change finrank K R ≤ 4
  omega

end Kernel21.D0.Pair