import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem flip_U (t u : Vec K) :
    p.switchWord (p.readU t u) = p.swap.readV t u := by
  funext i
  exact (trace_flip (d.U i.val) u t).symm

theorem flip_V (t u : Vec K) :
    p.switchWord (p.readV t u) = p.swap.readU t u := by
  funext i
  exact (trace_flip (d.V i.val) t u).symm

theorem switch_E {w : p.J → K} (hw : w ∈ p.spaceE e) :
    p.switchWord w ∈ p.swap.spaceG (p.dualFrame e) := by
  obtain ⟨x, hx⟩ := p.expandE e hw
  rw [hx, map_add, p.flip_U, p.flip_U]
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨p.parameter e w, rfl⟩, rfl⟩

theorem dual_parameters {w w' : p.J → K} (hw : w ∈ p.spaceE e) (hw' : w' ∈ p.spaceG e) :
    p.swap.parameterV (p.dualFrame e) (p.switchWord w) = p.parameter e w ∧
    p.swap.parameter (p.dualFrame e) (p.switchWord w') = p.parameterV e w' := by
  constructor
  · obtain ⟨x, hx⟩ := p.expandE e hw
    conv_lhs => rw [hx, map_add, p.flip_U, p.flip_U, map_add]
    exact (congrArg₂ (· + ·) (p.swap.parameter_Y (p.dualFrame e) x)
      (p.swap.parameter_N (p.dualFrame e) (p.parameter e w))).trans (zero_add _)
  · obtain ⟨y, hy⟩ := p.expandG e hw'
    conv_lhs => rw [hy, map_add, p.flip_V, p.flip_V, map_add]
    exact (congrArg₂ (· + ·) (p.swap.parameter_X (p.dualFrame e) y)
      (p.swap.parameter_T (p.dualFrame e) (p.parameterV e w'))).trans (zero_add _)

theorem dual_range_le (x y : Vec K) :
    (p.projection e x y).range.map (LinearEquiv.prodComm K (Vec K) (Vec K)).toLinearMap ≤
      (p.swap.projection (p.dualFrame e) y x).range := by
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  let A : p.swap.spaceE (p.dualFrame e) := ⟨_, p.switch_G e w.val.2.property⟩
  let B : p.swap.spaceG (p.dualFrame e) := ⟨_, p.switch_E e w.val.1.property⟩
  have he : (A,B) ∈ p.swap.matching (p.dualFrame e) y x := by
    rw [matching, LinearMap.mem_ker]
    change p.switchWord w.val.2.val * p.swap.readV p.q x -
      p.swap.readU p.r y * p.switchWord w.val.1.val = 0
    rw [← p.flip_U, ← p.flip_V, sub_eq_zero]
    funext i
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm _ (p.switchWord w.val.1.val i)]
    exact (p.matched e x y w (p.fromSwap i)).symm
  obtain ⟨h1,h2⟩ := p.dual_parameters e w.val.1.property w.val.2.property
  exact ⟨⟨(A,B), he⟩, Prod.ext h2 h1⟩

theorem swap_sees (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    p.swap.seesX y ∧ p.swap.sees x := by
  constructor
  · rintro i ⟨v, hv⟩
    change p.swap.readU p.r v i ≠ 0 at hv
    change p.swap.readU p.r y i ≠ 0
    rw [← p.flip_V] at hv ⊢
    exact hy (p.fromSwap i) ⟨v, hv⟩
  · rintro i ⟨u, hu⟩
    change p.swap.readV p.q u i ≠ 0 at hu
    change p.swap.readV p.q x i ≠ 0
    rw [← p.flip_U] at hu ⊢
    exact hx (p.fromSwap i) ⟨u, hu⟩

theorem dual_range (len : Fintype.card I = 21) (allY : EveryY K I) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (hd : p.dark.ncard = 2 ∨ p.dark.ncard = 3) :
    (p.projection e x y).range.map (LinearEquiv.prodComm K (Vec K) (Vec K)).toLinearMap =
      (p.swap.projection (p.dualFrame e) y x).range := by
  classical
  obtain ⟨h1,h2⟩ := p.swap_sees x y hx hy
  have h3 : p.swap.dark.ncard = p.dark.ncard := by
    rw [← p.swap.count_dark, p.swap_X, p.swap_Y, Set.inter_comm, p.count_dark]
  apply Submodule.eq_of_le_of_finrank_eq (p.dual_range_le e x y)
  rw [LinearEquiv.finrank_map_eq, p.projected_exact e len allY x y hx hy hd,
    p.swap.projected_exact (p.dualFrame e) len allY y x h1 h2 (by rw [h3]; exact hd)]

end Kernel21.D0.Pair