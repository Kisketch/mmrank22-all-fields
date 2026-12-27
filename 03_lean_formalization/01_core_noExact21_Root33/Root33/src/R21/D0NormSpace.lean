import R21.D0TrueRank
import R21.D0NormProduct

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem space_le (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    p.Pspace e x ⊔ p.Qspace e y ≤ p.Kspace x y := by
  rw [← p.norm_sup e x y hx hy]
  exact Submodule.map_mono (p.diff_range e x y)

theorem space_D4 (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (len : Fintype.card I = 21) (hm : finrank K (p.matching e x y) = 4) :
    p.Pspace e x ⊔ p.Qspace e y = p.Kspace x y := by
  rw [← p.norm_sup e x y hx hy, (p.match_rank e len x y).2 hm]
  rfl

theorem inter_dim [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.Pspace e x ⊓ p.Qspace e y : Submodule K (p.joint → K)) + p.ZX.ncard =
      finrank K (p.matching e x y) + 2 := by
  classical
  have h := Submodule.finrank_sup_add_finrank_inf_eq (p.Pspace e x) (p.Qspace e y)
  have h1 := p.P_dim e len allY cap hd hY x hx
  have h2 := p.Q_dim e len allY cap hd hY y hy
  have h3 := p.norm_rank e len allY cap hd hY x y hx hy
  omega

def axisX (x : Vec K) := (p.readULin p.q).range.map (p.normX x)
def axisY (y : Vec K) := (p.readVLin p.r).range.map (p.normY y)

theorem axisX_le (x : Vec K) : p.axisX x ≤ p.Pspace e x := Submodule.map_mono le_sup_left
theorem axisY_le (y : Vec K) : p.axisY y ≤ p.Qspace e y := Submodule.map_mono le_sup_left

theorem left_products (x y : Vec K) : p.axisX x * p.Qspace e y ≤ p.Kspace x y := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ _ ⟨w, hw, rfl⟩
  exact ⟨_, p.vanish_product_G e u hw, p.norm_factor x y (p.readU p.q u) w⟩

theorem right_products (x y : Vec K) : p.Pspace e x * p.axisY y ≤ p.Kspace x y := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨w, hw, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨_, p.vanish_product e v hw, p.norm_factor x y w (p.readV p.r v)⟩

theorem top_D4 (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (len : Fintype.card I = 21) (hm : finrank K (p.matching e x y) = 4) :
    p.Pspace e x * p.Qspace e y = ⊤ := by
  have hP : (1 : p.joint → K) ∈ p.Pspace e x :=
    p.axisX_le e x ⟨_, ⟨x, rfl⟩, p.normX_unit x hx⟩
  have hQ : (1 : p.joint → K) ∈ p.Qspace e y :=
    p.axisY_le e y ⟨_, ⟨y, rfl⟩, p.normY_unit y hy⟩
  have hl : p.Kspace x y ≤ p.Pspace e x * p.Qspace e y := by
    rw [← p.space_D4 e x y hx hy len hm]
    apply sup_le
    · intro z hz
      simpa only [mul_one] using Submodule.mul_mem_mul hz hQ
    · intro z hz
      simpa only [one_mul] using Submodule.mul_mem_mul hP hz
  have he := p.norm_all e x y hx hy
  rwa [sup_eq_right.mpr hl] at he

theorem single_D5 [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4)
    (hX : p.ZX.ncard = 3) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hm : finrank K (p.matching e x y) = 5) :
    p.Pspace e x ≤ p.Qspace e y := by
  classical
  have h := p.inter_dim e len allY cap hd hY x y hx hy
  have hu := p.P_dim e len allY cap hd hY x hx
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega))

end Kernel21.D0.Pair