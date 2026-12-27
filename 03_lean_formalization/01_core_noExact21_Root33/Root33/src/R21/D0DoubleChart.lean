import R21.D0DoubleCost

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

def supportCost (R : Submodule K (J → K)) (x : J → K) : Prop :=
  ∀ s : Set J, (∀ i, x i ≠ 0 → i ∈ s) →
    let r := finrank K (coordinateSection K R s)
    r + 3 ≤ s.ncard ∧ (r + 3 = s.ncard → s.ncard ≤ 4)

structure DoubleChart (K J : Type*) [Field K] [Fintype J] where
  X : Submodule K (J → K)
  Y : Submodule K (J → K)
  P : Submodule K (J → K)
  Q : Submodule K (J → K)
  R : Submodule K (J → K)
  B : Submodule K (J → K)
  x : J → K
  y : J → K
  card : Fintype.card J = 10
  rX : finrank K X = 2
  rY : finrank K Y = 2
  rP : finrank K P = 4
  rQ : finrank K Q = 4
  rR : finrank K R ≤ 4
  rB : finrank K B = 6
  unitX : (1 : J → K) ∈ X
  unitY : (1 : J → K) ∈ Y
  xX : x ∈ X
  yY : y ∈ Y
  nx : x ∉ K ∙ (1 : J → K)
  ny : y ∉ K ∙ (1 : J → K)
  XP : X ≤ P
  YQ : Y ≤ Q
  XA : X * Q ≤ B
  YA : P * Y ≤ B
  XC : X * (Q ⊓ R) ≤ R
  YC : (P ⊓ R) * Y ≤ R
  XY : X * Y ≤ R
  xQ : ∀ v ∈ Q, x*v ∈ R
  yP : ∀ v ∈ P, y*v ∈ R
  upper : P ⊔ Q ≤ B
  RB : R ≤ B
  total : B ⊔ P * Q = ⊤
  sep : ∀ a ∈ P, ∀ b ∈ Q, a + b ∈ R → a ∈ R ∧ b ∈ R
  pOut : ¬ P ≤ R
  qOut : ¬ Q ≤ R
  costX : supportCost R x
  costY : supportCost R y
  shortX : ∀ v ∈ X, v ≠ 0 → 3 ≤ {i | v i ≠ 0}.ncard
  shortY : ∀ v ∈ Y, v ≠ 0 → 3 ≤ {i | v i ≠ 0}.ncard

namespace Pair
variable {I : Type*} [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem y_short (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (y : Vec K) (hy : p.sees y)
    (w : p.joint → K) (hw : w ∈ p.axisY y) (hn : w ≠ 0) : 3 ≤ {i | w i ≠ 0}.ncard := by
  classical
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hw
  have hv : v ∉ K ∙ p.z := by
    rw [← p.kerY len,LinearMap.mem_ker]
    intro h
    exact hn (by rw [h,map_zero])
  let s := {i | (p.normY y (p.readVLin p.r v)) i ≠ 0}
  have hs : p.DY v ⊆ Subtype.val '' (p.onlyY Set.univ ∪ (Subtype.val '' s)) := by
    intro i hi
    let j : p.J := ⟨i,hi.1⟩
    have h : j ∈ p.activeY := ⟨v,hi.2⟩
    refine ⟨j,?_,rfl⟩
    by_cases ha : j ∈ p.activeX
    · exact Or.inr ⟨⟨j,ha,h⟩,div_ne_zero hi.2 (hy _ h),rfl⟩
    · exact Or.inl ⟨Set.mem_univ _,h,ha⟩
  have hl := (p.count_DY len v hv).trans (Set.ncard_le_ncard hs (Set.toFinite _))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hl
  have hh := hl.trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hh
  have h0 := (p.single_limits len allY Set.univ).2
  change 3 ≤ s.ncard
  omega

theorem realize_double [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) [Fintype p.joint] :
    ∃ C : DoubleChart K p.joint, C.P = p.Pspace e x ∧ C.Q = p.Qspace e y ∧
      C.X = p.axisX x ∧ C.Y = p.axisY y ∧ C.R = p.trueR x y ∧ C.B = p.Kspace x y := by
  classical
  obtain ⟨u,hu,hj,hu'⟩ := p.marked_X len allY hd hY x hx
  obtain ⟨v,hv,hk,hv'⟩ := p.marked_Y len allY hd hX y hy
  let z := p.normX x (p.readU p.q u)
  let w := p.normY y (p.readV p.r v)
  have hsize := p.joint_size len hd hY
  have hQ := p.Q_dim e len allY cap hd hY y hy
  have hr := (p.outside_basis e len allY cap hd hY).2
  have hxq (a) (ha : a ∈ p.Qspace e y) : z*a ∈ p.trueR x y := by
    obtain ⟨b,hb,rfl⟩ := ha
    refine ⟨_,mem_coordinateSection.mpr ⟨p.vanish_product_G e u hb,?_⟩,p.norm_factor x y _ _⟩
    intro i hi
    rw [Pi.mul_apply,hj _ hi,zero_mul]
  have hyp (a) (ha : a ∈ p.Pspace e x) : w*a ∈ p.trueR x y := by
    obtain ⟨b,hb,rfl⟩ := ha
    rw [mul_comm]
    refine ⟨_,mem_coordinateSection.mpr ⟨p.vanish_product e v hb,?_⟩,p.norm_factor x y _ _⟩
    intro i hi
    rw [Pi.mul_apply,hk _ hi,mul_zero]
  refine ⟨⟨p.axisX x,p.axisY y,p.Pspace e x,p.Qspace e y,p.trueR x y,p.Kspace x y,z,w,
    by rw [Set.fintypeCard_eq_ncard];omega,
    p.axisX_rank len allY hd x hx,p.axisY_rank len allY hd y hy,
    p.P_dim e len allY cap hd hY x hx,by omega,
    p.true_le_four e len allY cap hd hX hY x y hx hy,
    p.K_dim e len allY cap hd hY x y hx hy,
    ⟨_,⟨x,rfl⟩,p.normX_unit x hx⟩,⟨_,⟨y,rfl⟩,p.normY_unit y hy⟩,
    ⟨_,⟨u,rfl⟩,rfl⟩,⟨_,⟨v,rfl⟩,rfl⟩,hu',hv',p.axisX_le e x,p.axisY_le e y,
    p.left_products e x y,p.right_products e x y,p.cross_read e len allY cap hd hY x y hx hy,
    p.adjoint_read e len allY cap hd hY x y hx hy,p.axes_true x y hx hy,hxq,hyp,
    p.space_le e x y hx hy,p.true_rel_le x y,p.norm_all e x y hx hy,
    fun _ ha _ hb h => p.split_true e x y hx hy hr ha hb h,
    p.no_P_true e len allY cap hd hX hY x y hx hy,
    p.no_Q_true e len allY cap hd hX hY x y hx hy,
    p.cost_X cap x y hx hy u hu hj,p.cost_Y cap x y hx hy v hv hk,
    p.x_support_four len hd hY x hx,p.y_short len allY hd y hy⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

end Pair
end Kernel21.D0