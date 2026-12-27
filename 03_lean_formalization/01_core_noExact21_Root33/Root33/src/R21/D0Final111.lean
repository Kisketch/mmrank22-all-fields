import R21.D0Kill102
import R21.D0Adjustment

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem single_X_shared [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 4) : p.axisX x ≤ p.Qspace e y := by
  classical
  let C := p.singleChart e len allY cap hd hX hY x y hx hy hm
  have he : C.U = p.trueR x y := p.single_core e len allY cap hd hX hY x y hx hy hm
  change C.X ≤ C.Q
  apply C.not102
  · rw [he]
    exact p.y_true e x y (p.joint_Y hd hX)
  · rw [he]
    exact p.cross_read e len allY cap hd hY x y hx hy

theorem single_111 [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (y : Vec K) (hy : p.sees y) :
    ∃ x, p.seesX x ∧ finrank K (p.matching e x y) = 4 ∧
      p.axisX x ≤ p.Qspace e y ∧ ¬ p.axisY y ≤ p.Pspace e x ∧
      p.Pspace e x ⊔ p.axisY y = p.trueR x y ∧
      p.axisX x * (p.Qspace e y ⊓ p.trueR x y) ≤ p.trueR x y ∧
      p.Pspace e x * p.axisY y ≤ p.trueR x y ∧
      (∃ z ∈ p.axisX x, z ∉ K ∙ (1 : p.joint → K) ∧
        (∀ v ∈ p.Qspace e y, z * v ∈ p.trueR x y) ∧ 4 ≤ {i | z i ≠ 0}.ncard) := by
  classical
  obtain ⟨x,hx,hm,hn,he,_⟩ := p.single_frontier e len allY cap hd hX hY y hy
  exact ⟨x,hx,hm,p.single_X_shared e len allY cap hd hX hY x y hx hy hm,hn,he,
    p.cross_read e len allY cap hd hY x y hx hy,
    p.y_true e x y (p.joint_Y hd hX),
    p.adjusted_X e len allY cap hd hX hY x y hx hy hm⟩

end Kernel21.D0.Pair