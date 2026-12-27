import R21.D0SingleFinal

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem restrict_joint (S : Submodule K (p.J → K)) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y)
    (hr : p.rel p.jointᶜ = ⊥)
    (hS : S ≤ p.synth.ker)
    {w z : p.J → K} (hw : w ∈ S) (hz : z ∈ p.synth.ker)
    (he : p.normXY x y w = p.normXY x y z) : w = z := by
  have hm : w-z ∈ p.rel p.jointᶜ := by
    refine mem_coordinateSection.mpr ⟨p.synth.ker.sub_mem (hS hw) hz,?_⟩
    intro i hi
    have h : i ∈ p.joint := by simpa using hi
    have hu := congrFun he ⟨i,h⟩
    have hn := mul_ne_zero (hx i h.1) (hy i h.2)
    change w i / (p.readU p.q x i * p.readV p.r y i) =
      z i / (p.readU p.q x i * p.readV p.r y i) at hu
    rw [Pi.sub_apply, sub_eq_zero, ← div_mul_cancel₀ (w i) hn, ← div_mul_cancel₀ (z i) hn, hu]
  rw [hr] at hm
  exact sub_eq_zero.mp hm

theorem split_true (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hr : p.rel p.jointᶜ = ⊥)
    {a b : p.joint → K} (ha : a ∈ p.Pspace e x) (hb : b ∈ p.Qspace e y)
    (h : a + b ∈ p.trueR x y) : a ∈ p.trueR x y ∧ b ∈ p.trueR x y := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  obtain ⟨r,hr',he⟩ := h
  let A := u * p.readV p.r y
  let B := p.readU p.q x * v
  have hA : p.normXY x y A = p.normX x u := by
    unfold A
    rw [p.norm_factor,p.normY_unit y hy,mul_one]
  have hB : p.normXY x y B = p.normY y v := by
    unfold B
    rw [p.norm_factor,p.normX_unit x hx,one_mul]
  have h1 : A ∈ p.synth.ker := p.vanish_product e y hu
  have h2 : B ∈ p.synth.ker := p.vanish_product_G e x hv
  have eq : r = A + B := p.restrict_joint p.synth.ker x y hx hy hr le_rfl
    (mem_coordinateSection.mp hr').1 (p.synth.ker.add_mem h1 h2)
    (by rw [map_add,hA,hB]; exact he)
  have ha' : A ∈ p.rel p.joint := by
    refine mem_coordinateSection.mpr ⟨h1,?_⟩
    intro i hi
    have hz := (mem_coordinateSection.mp hr').2 i hi
    rw [eq,Pi.add_apply] at hz
    by_cases hy' : i ∈ p.activeY
    · have hx' : p.readU p.q x i = 0 :=
        Classical.byContradiction fun hn => hi ⟨⟨x,hn⟩,hy'⟩
      have h0 : B i = 0 := by simp [B,hx']
      rwa [h0,add_zero] at hz
    · simp [A,p.invisible hy']
  have hb' : B ∈ p.rel p.joint := by
    have h0 := (p.rel p.joint).sub_mem hr' ha'
    rwa [eq,add_sub_cancel_left] at h0
  exact ⟨⟨A,ha',hA⟩,⟨B,hb',hB⟩⟩

theorem common_true (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hr : p.rel p.jointᶜ = ⊥) : p.Pspace e x ⊓ p.Qspace e y ≤ p.trueR x y := by
  intro w hw
  exact (p.split_true e x y hx hy hr hw.1 ((p.Qspace e y).neg_mem hw.2)
    (by rw [add_neg_cancel]; exact Submodule.zero_mem _)).1

theorem axes_true (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    p.axisX x * p.axisY y ≤ p.trueR x y := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩ _ ⟨_,⟨v,rfl⟩,rfl⟩
  obtain ⟨a⟩ := p.frame_exists
  refine ⟨_,mem_coordinateSection.mpr ⟨(p.four a u v).1,?_⟩,p.norm_factor x y _ _⟩
  intro i hi
  rw [Pi.mul_apply]
  by_cases h0 : p.readU p.q u i = 0
  · rw [h0,zero_mul]
  · rw [p.invisible (show i ∉ p.activeY from fun h => hi ⟨⟨u,h0⟩,h⟩),mul_zero]

theorem adjoint_read [Infinite K] (len : Fintype.card I = 21)
    (allY : EveryY K I) (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    (p.Pspace e x ⊓ p.trueR x y) * p.axisY y ≤ p.trueR x y := by
  classical
  apply Submodule.mul_le.mpr
  rintro _ ⟨⟨w, hw, rfl⟩, h⟩ _ ⟨_, ⟨v,rfl⟩,rfl⟩
  have hh : p.normXY x y (w * p.readV p.r y) ∈ p.trueR x y := by
    rw [p.norm_factor, p.normY_unit y hy, mul_one]
    exact h
  have h0 := p.lift_unique e len allY cap hd hY x y hx hy _
    (p.vanish_product e y hw) hh
  refine ⟨_,mem_coordinateSection.mpr ⟨p.vanish_product e v hw, ?_⟩,p.norm_factor x y _ _⟩
  intro i hi
  have he := (mem_coordinateSection.mp h0).2 i hi
  rw [Pi.mul_apply] at he ⊢
  by_cases hai : i ∈ p.activeY
  · exact mul_eq_zero_of_left ((mul_eq_zero.mp he).resolve_right (hy i hai)) _
  · exact mul_eq_zero_of_right _ (p.invisible hai v)

end Kernel21.D0.Pair