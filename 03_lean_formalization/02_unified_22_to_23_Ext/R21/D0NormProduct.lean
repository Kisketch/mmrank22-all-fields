import R21.D0NormQ

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def normX (x : Vec K) := normRead p.joint (p.readU p.q x)
def normY (y : Vec K) := normRead p.joint (p.readV p.r y)
def normXY (x y : Vec K) := normRead p.joint (p.readU p.q x * p.readV p.r y)

theorem norm_factor (x y : Vec K) (w z : p.J → K) :
    p.normXY x y (w * z) = p.normX x w * p.normY y z := by
  ext i
  change (w i.val * z i.val) / (p.readU p.q x i.val * p.readV p.r y i.val) =
    (w i.val / p.readU p.q x i.val) * (z i.val / p.readV p.r y i.val)
  exact (div_mul_div_comm _ _ _ _).symm

theorem normX_unit (x : Vec K) (hx : p.seesX x) :
    p.normX x (p.readU p.q x) = 1 := by
  funext i
  exact div_self (hx i.val i.property.1)

theorem normY_unit (y : Vec K) (hy : p.sees y) :
    p.normY y (p.readV p.r y) = 1 := by
  funext i
  exact div_self (hy i.val i.property.2)

theorem norm_diff (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (z : p.spaceE e × p.spaceG e) :
    p.normXY x y (p.difference e x y z) = p.normX x z.1.val - p.normY y z.2.val := by
  change p.normXY x y (z.1.val * p.readV p.r y - p.readU p.q x * z.2.val) = _
  rw [map_sub, p.norm_factor, p.norm_factor, p.normX_unit x hx, p.normY_unit y hy,
    one_mul, mul_one]

theorem norm_sup (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    (p.difference e x y).range.map (p.normXY x y) = p.Pspace e x ⊔ p.Qspace e y := by
  classical
  apply le_antisymm
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [p.norm_diff e x y hx hy]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨w.1.val,w.1.property,rfl⟩)
      (Submodule.mem_sup_right ⟨w.2.val,w.2.property,rfl⟩)
  · apply sup_le
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨_, ⟨(⟨w,hw⟩,0),rfl⟩, ?_⟩
      rw [p.norm_diff e x y hx hy]
      change p.normX x w - p.normY y 0 = p.normX x w
      rw [map_zero, sub_zero]
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨_, ⟨(0,-(⟨w,hw⟩ : p.spaceG e)),rfl⟩, ?_⟩
      rw [p.norm_diff e x y hx hy]
      change p.normX x 0 - p.normY y (-w) = p.normY y w
      rw [map_zero, map_neg, sub_neg_eq_add, zero_add]

theorem norm_rank [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.Pspace e x ⊔ p.Qspace e y : Submodule K (p.joint → K)) +
      finrank K (p.matching e x y) = 10 := by
  classical
  have hz : coordinateSection K (p.difference e x y).range p.jointᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨hm, hz⟩ := mem_coordinateSection.mp hw
    have he : w ∈ p.rel p.jointᶜ := mem_coordinateSection.mpr ⟨p.diff_range e x y hm, hz⟩
    rw [(p.outside_basis e len allY cap hd hY).2] at he
    exact he
  have hr := norm_dimension p.joint (p.readU p.q x * p.readV p.r y)
    (fun i hi => mul_ne_zero (hx _ hi.1) (hy _ hi.2)) (p.difference e x y).range
  rw [hz, finrank_bot, add_zero] at hr
  have h := (p.difference e x y).finrank_range_add_finrank_ker
  rw [Module.finrank_prod, p.rankE e len, p.rankG e len] at h
  rw [← p.norm_sup e x y hx hy]
  unfold normXY
  rw [hr]
  exact h

theorem norm_all (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    p.Kspace x y ⊔ p.Pspace e x * p.Qspace e y = ⊤ := by
  classical
  let A := p.Kspace x y ⊔ p.Pspace e x * p.Qspace e y
  have htop : A.comap (p.normXY x y) = ⊤ := by
    apply p.generate e
    · intro w hw
      exact Submodule.mem_sup_left ⟨w,hw,rfl⟩
    · intro u v
      change p.normXY x y _ ∈ A
      rw [p.norm_factor]
      refine Submodule.mem_sup_right (Submodule.mul_mem_mul ?_ ?_)
      · exact ⟨_,Submodule.mem_sup_right ⟨u,rfl⟩,rfl⟩
      · exact ⟨_,Submodule.mem_sup_right ⟨v,rfl⟩,rfl⟩
  apply top_unique
  intro w _
  let v := fun i : p.J => if h : i ∈ p.joint then
    w ⟨i,h⟩ * (p.readU p.q x i * p.readV p.r y i) else 0
  have hv : v ∈ A.comap (p.normXY x y) := by rw [htop]; exact Submodule.mem_top
  have he : p.normXY x y v = w := by
    funext i
    have hn := mul_ne_zero (hx _ i.property.1) (hy _ i.property.2)
    change v i.val / (p.readU p.q x i.val * p.readV p.r y i.val) = w i
    simp only [v, dif_pos i.property, mul_div_cancel_right₀ _ hn]
  rw [← he]
  exact hv

end Kernel21.D0.Pair