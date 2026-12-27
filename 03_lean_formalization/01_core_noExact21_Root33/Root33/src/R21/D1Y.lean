import R21.D1Both2
import R21.D1Product2
import R21.D1Complement
import R21.D1PlaneKill2
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem one_y_kill (len : Fintype.card I = 21) (cap : WPlanes d)
    (s : Set p.J) (hs : p.stable s) (ht : s ⊆ p.darkᶜ) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    {i j : p.J} (hi : i ∈ p.onlyY s) (hj : j ∈ p.both s)
    (hh : (finrank K (p.rel s) = 2 ∧ s.ncard = 5 ∧ (p.onlyX s).ncard = 0) ∨
      (finrank K (p.rel s) = 3 ∧ s.ncard = 7 ∧ (p.onlyX s).ncard ≤ 1 ∧
        4 ≤ (p.both s).ncard)) : False := by
  let X := p.readU p.q x
  let Y := p.readV p.r y
  let A := p.cutBoth s i j
  let n := finrank K (p.rel s) - 2
  have hi' : i ∉ p.both s := fun h => hi.2.2 h.2.1
  obtain ⟨u₀,hu₀⟩ := p.hitY e s x y hy he hi
  have ha := p.rank_cut_both e s hs x y hx hy hi' hj
    ⟨_,p.cutL_mem e s hs y u₀,hu₀⟩
  have hd : finrank K A ≤ n := by unfold A n; omega
  have hn : n ≤ 1 := by unfold n; omega
  have hb : (p.onlyX s).ncard ≤ n := by unfold n; omega
  have hY (k) (hk : k ∈ s) (h0 : Y k = 0) : k ∈ p.onlyX s := by
    have h1 : k ∉ p.activeY := fun h => hy k h h0
    exact ⟨hk,Classical.byContradiction (fun h2 =>
      ht hk ⟨fun t => Classical.byContradiction (fun h => h2 ⟨t,h⟩),h1⟩),h1⟩
  have hB (k) (hk : k ∈ p.onlyX s) : Y k = 0 ∧ ∃ z ∈ A, z k ≠ 0 := by
    obtain ⟨v,hv⟩ := p.hitX e s x y hx he hk
    exact ⟨p.invisible hk.2.2 y,
      p.cut_both_hit e s hs x y hx hy hj (fun h => hk.2.2 h.2.2)
        _ (p.cutR_mem e s hs x v) (p.cutR_zero e s x v hi) hi' hv⟩
  obtain ⟨L,hL,hprod⟩ := small_product_space s Y X (p.onlyX s) A n hn hd hb hY hB
  obtain ⟨U,hU,hsmall,hlift⟩ := p.lift_error_space s L
  have hcard : finrank K (p.image s) + finrank K (p.rel s) = s.ncard := p.card_rel s
  have hc := p.stable_complement_bound s hs
  let r := d.U i.val *ᵥ e.t
  have hread (u : Vec K) : p.readU e.t u i = r ⬝ᵥ u := by
    unfold readU r
    rw [mul_vecMulVec,trace_vecMulVec]
  have hr : r ≠ 0 := by
    intro h0
    apply hu₀
    rw [leftCut,coordinateProjection_apply,Set.indicator_of_mem hi.1,Pi.mul_apply,hread,h0,
      zero_dotProduct,zero_mul]
  apply p.right_plane_kill len cap s (by omega) r hr U hU (by unfold n at hL; omega)
  intro u hu v
  rw [← p.synth_full_shift e x y j u v,mul_comm]
  apply hlift
  have hi0 : X i = 0 := Classical.byContradiction fun h => hi.2.2 ⟨x,h⟩
  have hvA : coordinateProjection K s (p.shiftedV e y v j * X) ∈ A := by
    rw [mul_comm]
    exact ⟨⟨p.shifted_right_mem e s hs x y v j,by
      change coordinateProjection K s (X * p.shiftedV e y v j) i = 0
      simp [hi.1,hi0]⟩,p.shifted_right_zero e s x y v hj hy⟩
  have hui : p.shiftedU e x u j i = 0 := by
    change p.readU e.t u i - (p.readU e.t u j / p.readU p.q x j) * X i = 0
    rw [hread,hu,hi0,mul_zero,sub_zero]
  let w := coordinateProjection K s (Y * p.shiftedU e x u j)
  have hwi : w i = 0 := by simp [w,hi.1,hui]
  have hw : w ∈ A := by
    unfold w
    rw [mul_comm]
    exact ⟨⟨p.shifted_left_mem e s hs x y u j,by rw [mul_comm]; exact hwi⟩,
      p.shifted_left_zero e s x y u hj hx⟩
  apply hprod _ _ hvA hw
  intro k hk hkx
  have hxk : k ∉ p.activeX := fun h => hx k h hkx
  have hyk : k ∈ p.activeY := Classical.byContradiction fun h =>
    ht hk ⟨fun t => Classical.byContradiction (fun h' => hxk ⟨t,h'⟩),h⟩
  have hwk : w k = 0 := by
    rcases hh with h | h
    · have hz : A = ⊥ := Submodule.finrank_eq_zero.mp (by unfold n at hd; omega)
      have : w = 0 := by simpa [hz] using hw
      rw [this]; rfl
    · exact p.onlyY_vanishes e s hs x y hx hy he hi hj h.1 h.2.2.2 w hw.1.1 hwi k ⟨hk,hyk,hxk⟩
  change coordinateProjection K s (Y * p.shiftedU e x u j) k = 0 at hwk
  rw [coordinateProjection_apply, Set.indicator_of_mem hk,Pi.mul_apply] at hwk
  exact (mul_eq_zero.mp hwk).resolve_left (hy k hyk)

#print axioms one_y_kill
end Kernel21.D0.Pair
