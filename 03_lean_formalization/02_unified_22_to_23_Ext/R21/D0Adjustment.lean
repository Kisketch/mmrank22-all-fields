import R21.D0SingleCore

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem lift_unique [Infinite K] (e : p.Frame) (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (z : p.J → K) (hz : z ∈ p.synth.ker)
    (ht : p.normXY x y z ∈ p.trueR x y) : z ∈ p.rel p.joint := by
  classical
  obtain ⟨w,hw,he⟩ := ht
  have hk : w - z ∈ p.rel p.jointᶜ := by
    refine mem_coordinateSection.mpr ⟨Submodule.sub_mem _ (mem_coordinateSection.mp hw).1 hz, ?_⟩
    intro i hi
    have h : i ∈ p.joint := by simpa using hi
    have hu := congrFun he ⟨i,h⟩
    have hn := mul_ne_zero (hx i h.1) (hy i h.2)
    change w i / (p.readU p.q x i * p.readV p.r y i) =
      z i / (p.readU p.q x i * p.readV p.r y i) at hu
    rw [Pi.sub_apply, sub_eq_zero, ← div_mul_cancel₀ (w i) hn, ← div_mul_cancel₀ (z i) hn, hu]
  rw [(p.outside_basis e len allY cap hd hY).2] at hk
  rwa [← sub_eq_zero.mp (show w - z = 0 from hk)]

theorem cross_read [Infinite K] (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    p.axisX x * (p.Qspace e y ⊓ p.trueR x y) ≤ p.trueR x y := by
  classical
  apply Submodule.mul_le.mpr
  rintro _ ⟨_, ⟨u,rfl⟩,rfl⟩ _ ⟨⟨w, hw, rfl⟩, h⟩
  have hh : p.normXY x y (p.readU p.q x * w) ∈ p.trueR x y := by
    rw [p.norm_factor, p.normX_unit x hx, one_mul]
    exact h
  have h0 := p.lift_unique e len allY cap hd hY x y hx hy _
    (p.vanish_product_G e x hw) hh
  refine ⟨_,mem_coordinateSection.mpr ⟨p.vanish_product_G e u hw, ?_⟩,p.norm_factor x y _ _⟩
  intro i hi
  have he := (mem_coordinateSection.mp h0).2 i hi
  rw [Pi.mul_apply] at he ⊢
  by_cases hai : i ∈ p.activeX
  · exact mul_eq_zero_of_right _ ((mul_eq_zero.mp he).resolve_left (hx _ hai))
  · exact mul_eq_zero_of_left (Classical.byContradiction fun hn => hai ⟨u,hn⟩) _

theorem adjusted_X [Infinite K] (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d) (hd : p.dark.ncard = 3)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (hm : finrank K (p.matching e x y) = 4) :
    ∃ z ∈ p.axisX x, z ∉ K ∙ (1 : p.joint → K) ∧
      (∀ v ∈ p.Qspace e y, z * v ∈ p.trueR x y) ∧ 4 ≤ {i | z i ≠ 0}.ncard := by
  classical
  have hj := p.joint_Y hd hX
  have hc := p.single_add
  rw [hd, ← p.count_Y,hY] at hc
  have hs : p.singleX.ncard = 1 := by omega
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hs
  obtain ⟨u,hu,hui⟩ := p.direction_away i
  let z := p.normX x (p.readU p.q u)
  have hz (j : p.J) (h : j ∉ p.joint) : p.readU p.q u j = 0 := by
    rw [hj] at h
    by_contra hn
    have h' : j ∈ p.singleX := ⟨⟨_,hn⟩, h⟩
    rw [hi, Set.mem_singleton_iff] at h'
    exact hn (h'.symm ▸ hui)
  refine ⟨z, ⟨_,⟨u,rfl⟩,rfl⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have hk : u - c • x ∈ K ∙ p.a := by
      apply p.X_joint_kernel len allY hd
      intro j hj'
      have hh := congrFun hc ⟨j,hj'⟩
      change c * 1 = p.readU p.q u j / p.readU p.q x j at hh
      rw [mul_one] at hh
      change p.readULin p.q (u - c • x) j = 0
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      exact sub_eq_zero.mpr ((div_eq_iff (hx _ hj'.1)).mp hh.symm)
    rw [← p.kerX len,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero] at hk
    have h0 : c = 0 := by
      have h := congrFun hk i
      rw [Pi.smul_apply,smul_eq_mul] at h
      have ha : i ∈ p.singleX := by rw [hi]; exact Set.mem_singleton _
      exact (mul_eq_zero.mp (h.symm.trans hui)).resolve_right (hx _ ha.1)
    rw [h0,zero_smul] at hk
    exact hu (by rw [← p.kerX len, LinearMap.mem_ker]; exact hk)
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨_,mem_coordinateSection.mpr ⟨p.vanish_product_G e u hw,?_⟩,p.norm_factor x y _ _⟩
    intro j h
    rw [Pi.mul_apply, hz _ h, zero_mul]
  · have hsub : p.DX u ⊆ Subtype.val '' (Subtype.val '' {j | z j ≠ 0}) := by
      intro j h
      let k : p.J := ⟨j,h.1⟩
      have hk : k ∈ p.joint := Classical.byContradiction fun hn => h.2 (hz k hn)
      exact ⟨k,⟨⟨k,hk⟩, div_ne_zero h.2 (hx k hk.1),rfl⟩,rfl⟩
    have hh := (p.count_DX len u hu).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective] at hh

end Kernel21.D0.Pair