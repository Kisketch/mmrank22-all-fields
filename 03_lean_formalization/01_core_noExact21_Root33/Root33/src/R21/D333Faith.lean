import R21.D333Dual
import R21.D333Free2
import R21.D0DualMatch
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

include e in
theorem three_no_hidden (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    p.onSet e p.ZY = ⊥ := by
  by_contra hne
  obtain ⟨c,hc,hrow⟩ := p.row_witness e len p.ZY (by omega)
    (p.hole_DX (by rw [p.count_dark,hd]; decide)) hne
  obtain ⟨a,ha,_,ha2⟩ := p.mixed e len allY x y hx hy
  have hA := (d.rotate.rotate.finrank_span_coefficients_le_ncard p.ZY).trans hY.le
  rcases row_forces_line (p.projection e x y).range (Submodule.span K (d.W '' p.ZY))
      hA c hc hrow a ha2
      (fun b hb => p.dark_span Set.inter_subset_right (p.alternating e x y hx hy a b ha hb)) with h|h
  · exact (p.projection_free e len allY x y hx hy hd hX hY a.2).2 h
  · exact (p.projection_free e len allY x y hx hy hd hX hY c).1 h

theorem three_injections (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    (∀ w ∈ p.spaceE e, w * p.readV p.r y = 0 → w = 0) ∧
    (∀ w ∈ p.spaceG e, p.readU p.q x * w = 0 → w = 0) := by
  constructor
  · intro w hw hz
    have hm : w ∈ p.onSet e p.ZY := by
      apply mem_coordinateSection.mpr
      refine ⟨hw,?_⟩
      intro j hj
      have hact : j ∈ p.activeY := by
        by_contra hn
        exact hj ⟨j.property,fun t => p.invisible hn t⟩
      exact (mul_eq_zero.mp (congrFun hz j : w j * p.readV p.r y j = 0)).resolve_right (hy j hact)
    rw [p.three_no_hidden e len allY x y hx hy hd hX hY] at hm
    exact hm
  · obtain ⟨hx',hy'⟩ := p.swap_sees x y hx hy
    apply p.injectY_of_dual e x hx
    have hds : p.swap.dark.ncard = 3 := by
      rw [← p.swap.count_dark,p.swap_X,p.swap_Y,Set.inter_comm,p.count_dark,hd]
    have h := p.swap.three_no_hidden (p.dualFrame e) len allY y x hx' hy' hds
      (by rw [p.swap_X,hY]) (by rw [p.swap_Y,hX])
    rwa [p.swap_Y] at h

#print axioms three_no_hidden
#print axioms three_injections
end Kernel21.D0.Pair
