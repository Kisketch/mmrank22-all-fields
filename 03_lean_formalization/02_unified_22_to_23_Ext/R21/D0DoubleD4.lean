import R21.D0NoLevels

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem double_has_D4 [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (y : Vec K) (hy : p.sees y) :
    ∃ x, p.seesX x ∧ finrank K (p.matching e x y) = 4 := by
  classical
  by_contra! hn
  have h5 (x) (hx : p.seesX x) :
      finrank K (p.matching e x y) = 5 ∧ finrank K (p.projection e x y).ker = 2 :=
    (p.delta_three_dimensions e len allY x y hx hy hd).resolve_left (fun h => hn x hx h.1)
  obtain ⟨x,hx⟩ := p.seesX_exists
  obtain ⟨s,hs,ht,h1,h2,he⟩ := p.shared_indicator e len allY hd x y hx hy (fun u h => (h5 u h).2)
  obtain ⟨C,hP,hQ,hA,hB,_,_⟩ := p.realize_double e len allY cap hd hX hY x y hx hy
  have hw := p.inter_dim e len allY cap hd hY x y hx hy
  rw [(h5 _ hx).1,hX] at hw
  apply C.no_shared_levels (by rw [hA,hB,he]) _ s hs ht (by rw [hA];exact h1) (by rw [hA];exact h2)
  unfold DoubleChart.W
  rw [hP,hQ]
  omega

theorem double_frontier [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4)
    (y : Vec K) (hy : p.sees y) [Fintype p.joint] :
    ∃ x, p.seesX x ∧ finrank K (p.matching e x y) = 4 ∧
      ∃ C : DoubleChart K p.joint, C.P = p.Pspace e x ∧ C.Q = p.Qspace e y ∧
        C.X = p.axisX x ∧ C.Y = p.axisY y ∧ C.R = p.trueR x y ∧ C.B = p.Kspace x y ∧
        C.X ≠ C.Y ∧ finrank K C.W = 2 ∧ finrank K C.R = 4 ∧ C.P * C.Q = ⊤ := by
  classical
  obtain ⟨x,hx,hm⟩ := p.double_has_D4 e len allY cap hd hX hY y hy
  obtain ⟨C,hP,hQ,hA,hB,hR,hK⟩ := p.realize_double e len allY cap hd hX hY x y hx hy
  have hi := p.inter_dim e len allY cap hd hY x y hx hy
  have hr := p.true_relations_D4 e len allY x y hx hy hm hd hY
  have hc : finrank K (p.projection e x y).ker = 1 := by
    rcases p.delta_three_dimensions e len allY x y hx hy hd with h|h
    · exact h.2
    · omega
  refine ⟨x,hx,hm,C,hP,hQ,hA,hB,hR,hK,?_,?_,?_,?_⟩
  · rw [hA,hB]; exact p.axes_distinct e len x y hx hy hc
  · unfold DoubleChart.W
    rw [hP,hQ]
    omega
  · rw [hR];omega
  · rw [hP,hQ];exact p.top_D4 e x y hx hy len hm

end Kernel21.D0.Pair