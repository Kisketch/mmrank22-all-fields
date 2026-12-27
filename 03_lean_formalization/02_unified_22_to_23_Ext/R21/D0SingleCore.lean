import R21.D0A210

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem single_no_axis [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 4) : ¬ p.axisY y ≤ p.Pspace e x := by
  classical
  exact (p.singleChart e len allY cap hd hX hY x y hx hy hm).no_Y_in_P

theorem single_core [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 4) : p.Pspace e x ⊔ p.axisY y = p.trueR x y := by
  classical
  have hmul := p.y_true e x y (p.joint_Y hd hX)
  have hp : (1 : p.joint → K) ∈ p.Pspace e x :=
    p.axisX_le e x ⟨_,⟨x,rfl⟩,p.normX_unit x hx⟩
  have hq : (1 : p.joint → K) ∈ p.axisY y := ⟨_,⟨y,rfl⟩,p.normY_unit y hy⟩
  have hle : p.Pspace e x ⊔ p.axisY y ≤ p.trueR x y := by
    apply sup_le
    · intro z hz
      simpa only [mul_one] using hmul (Submodule.mul_mem_mul hz hq)
    · intro z hz
      simpa only [one_mul] using hmul (Submodule.mul_mem_mul hp hz)
  have hn := p.single_no_axis e len allY cap hd hX hY x y hx hy hm
  have hlt : p.Pspace e x < p.Pspace e x ⊔ p.axisY y :=
    lt_of_le_of_ne le_sup_left (fun he => hn (le_sup_right.trans he.ge))
  have hu := Submodule.finrank_lt_finrank_of_lt hlt
  have hr := p.true_relations_D4 e len allY x y hx hy hm hd hY
  have hP := p.P_dim e len allY cap hd hY x hx
  exact Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (by omega))

theorem single_frontier [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (y : Vec K) (hy : p.sees y) :
    ∃ x, p.seesX x ∧ finrank K (p.matching e x y) = 4 ∧
      ¬ p.axisY y ≤ p.Pspace e x ∧ p.Pspace e x ⊔ p.axisY y = p.trueR x y ∧
      p.Pspace e x * p.Qspace e y = ⊤ := by
  obtain ⟨x,hx,hm⟩ := p.single_has_D4 e len allY cap hd hX hY y hy
  exact ⟨x,hx,hm,p.single_no_axis e len allY cap hd hX hY x y hx hy hm,
    p.single_core e len allY cap hd hX hY x y hx hy hm,p.top_D4 e x y hx hy len hm⟩

end Kernel21.D0.Pair