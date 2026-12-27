import R21.D4Half05
import R21.D4Both05b
import R21.D333Last
import R21.D0DualMatch
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem first_rank_two05 [Infinite K] (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    finrank K ((p.projection e x y).range.map (LinearMap.fst K (Vec K) (Vec K))) = 2 := by
  have hd : p.dark.ncard = 3 := by rw [← p.count_dark,p.actual_three len]
  have allY : EveryY K I := actual_every_Y len
  obtain ⟨hm,_,_,_,_⟩ := p.remaining_four e len x y hx hy hX hY
  obtain ⟨_,hV,_,hl,hr⟩ := p.last_dimensions e len x y hx hy hX hY
  obtain ⟨hx2,hy2⟩ := p.active_pure_dims len x y hx hy
  rcases hl with h|h
  · exact h
  let M := (p.projection e x y).range
  have hleft : finrank K ((LinearMap.fst K (Vec K) (Vec K)).comp M.subtype).range = 3 := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    exact h
  have hright : ((LinearMap.snd K (Vec K) (Vec K)).comp M.subtype).range =
      M.map (LinearMap.snd K (Vec K) (Vec K)) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  exfalso
  rcases hr with h2|h3
  · exact p.left_full_exclusion05 e len allY x y hx hy hd hX hY hleft
      (by rw [hright]; exact h2) (p.active_support_X len x hx) hm hx2 hy2 hV
  · exact p.full_pair_excluded e len allY x y hx hy hd hX hY hm hleft (by rw [hright];exact h3)

theorem two_projections05 [Infinite K] (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let M := (p.projection e x y).range
    finrank K (M.map (LinearMap.fst K (Vec K) (Vec K))) = 2 ∧
    finrank K (M.map (LinearMap.snd K (Vec K) (Vec K))) = 2 := by
  have hd : p.dark.ncard = 3 := by rw [← p.count_dark,p.actual_three len]
  obtain ⟨hy',hx'⟩ := p.swap_sees x y hx hy
  have h := p.swap.first_rank_two05 (p.dualFrame e) len y x hy' hx'
    (by rw [p.swap_X,hY]) (by rw [p.swap_Y,hX])
  rw [← p.dual_range e len (actual_every_Y len) x y hx hy (Or.inr hd),← Submodule.map_comp] at h
  exact ⟨p.first_rank_two05 e len x y hx hy hX hY,h⟩

#print axioms two_projections05
end Kernel21.D0.Pair
