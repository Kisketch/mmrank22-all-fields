import R21.D0Chart
import R21.D0XCost

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem axisY_rank (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (y : Vec K) (hy : p.sees y) : finrank K (p.axisY y) = 2 := by
  classical
  have he := norm_dimension p.joint (p.readV p.r y) (fun i hi => hy _ hi.2)
    (p.readVLin p.r).range
  have hz : coordinateSection K (p.readVLin p.r).range p.jointᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨⟨u,rfl⟩, h⟩ := mem_coordinateSection.mp hw
    have hu : u ∈ K ∙ p.z := by
      by_contra hn
      have hsub : p.DY u ⊆ Subtype.val '' p.onlyY Set.univ := by
        intro i hi
        let j : p.J := ⟨i, hi.1⟩
        have hj : j ∈ p.activeY := ⟨u,hi.2⟩
        exact ⟨j, ⟨Set.mem_univ _, hj, fun h' => hi.2 (h j (fun h0 => h0 ⟨h',hj⟩))⟩, rfl⟩
      have hb := (p.count_DY len u hn).trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hb
      have h1 := (p.single_limits len allY Set.univ).2
      omega
    rw [← p.kerY len] at hu
    exact LinearMap.mem_ker.mp hu
  rw [hz, finrank_bot, add_zero, p.rankY len] at he
  exact he

theorem axes_distinct (e : p.Frame) (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hc : finrank K (p.projection e x y).ker = 1) : p.axisX x ≠ p.axisY y := by
  classical
  intro he
  have hsub : (p.readULin p.q).range ≤ (p.pureRead e x y).range := by
    rintro _ ⟨u,rfl⟩
    have hm : p.normX x (p.readU p.q u) ∈ p.axisY y := by rw [← he]; exact ⟨_,⟨u,rfl⟩,rfl⟩
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := hm
    have he' : p.readU p.q u * p.readV p.r y = p.readU p.q x * p.readV p.r v := by
      funext i
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases hai : i ∈ p.activeX
      · by_cases hbi : i ∈ p.activeY
        · have h := congrFun hv ⟨i, hai, hbi⟩
          change p.readV p.r v i / p.readV p.r y i = p.readU p.q u i / p.readU p.q x i at h
          rw [mul_comm (p.readU p.q x i)]
          exact ((div_eq_div_iff (hy i hbi) (hx i hai)).mp h).symm
        · rw [p.invisible hbi, p.invisible hbi, mul_zero, mul_zero]
      · have hz (a) : p.readU p.q a i = 0 := Classical.byContradiction fun h => hai ⟨a,h⟩
        rw [hz, hz, zero_mul, zero_mul]
    let A : p.spaceE e := ⟨p.readU p.q u, Submodule.mem_sup_left ⟨u,rfl⟩⟩
    let B : p.spaceG e := ⟨p.readV p.r v, Submodule.mem_sup_left ⟨v,rfl⟩⟩
    let w : p.matching e x y := ⟨(A,B),LinearMap.mem_ker.mpr (sub_eq_zero.mpr he')⟩
    have hw : w ∈ (p.projection e x y).ker :=
      LinearMap.mem_ker.mpr (Prod.ext (p.parameter_X e u) (p.parameter_Y e v))
    exact ⟨⟨w,hw⟩,rfl⟩
  have hb := (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le (p.pureRead e x y))
  rw [p.rankX len, hc] at hb
  omega

noncomputable def singleChart [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 4) [Fintype p.joint] : SingleChart K p.joint where
  X := p.axisX x
  Y := p.axisY y
  P := p.Pspace e x
  Q := p.Qspace e y
  R := p.Kspace x y
  card := by
    have h := p.joint_size len hd hY
    rw [Set.fintypeCard_eq_ncard]
    omega
  rX := p.axisX_rank len allY hd x hx
  rY := p.axisY_rank len allY hd y hy
  rP := p.P_dim e len allY cap hd hY x hx
  rQ := by have h := p.Q_dim e len allY cap hd hY y hy; omega
  rR := p.K_dim e len allY cap hd hY x y hx hy
  hX := ⟨_,⟨x,rfl⟩,p.normX_unit x hx⟩
  hY := ⟨_,⟨y,rfl⟩,p.normY_unit y hy⟩
  hXY := p.axes_distinct e len x y hx hy (by
    rcases p.delta_three_dimensions e len allY x y hx hy hd with h|h
    · exact h.2
    · omega)
  hXP := p.axisX_le e x
  hYQ := p.axisY_le e y
  sum := p.space_D4 e x y hx hy len hm
  left := p.left_products e x y
  right := p.right_products e x y
  total := p.top_D4 e x y hx hy len hm
  short := p.x_support_four len hd hY x hx
  overlap := fun z hz hn w => p.x_joint_cost e hd hX hY x y hx hy z w hz hn

end Kernel21.D0.Pair