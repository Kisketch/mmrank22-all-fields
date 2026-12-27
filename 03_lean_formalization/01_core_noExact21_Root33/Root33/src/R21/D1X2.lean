import R21.D1Both2
import R21.D1Product2
import R21.D1Complement
import R21.D1PlaneKill2
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem one_x_kill (len : Fintype.card I = 21) (cap : WPlanes d)
    (s : Set p.J) (hs : p.stable s) (ht : s ⊆ p.darkᶜ) (x y : Vec K)
    (hx : p.seesX x) (hy : p.sees y) (he : (p.difference e x y).range = p.synth.ker)
    {i j : p.J} (hi : i ∈ p.onlyX s) (hj : j ∈ p.both s)
    (hh : (finrank K (p.rel s) = 2 ∧ s.ncard = 5 ∧ (p.onlyY s).ncard = 0) ∨
      (finrank K (p.rel s) = 3 ∧ s.ncard = 7 ∧ (p.onlyY s).ncard ≤ 1 ∧
        4 ≤ (p.both s).ncard)) : False := by
  let X := p.readU p.q x
  let Y := p.readV p.r y
  let A := p.cutBoth s i j
  let n := finrank K (p.rel s) - 2
  have hi' : i ∉ p.both s := fun h => hi.2.2 h.2.2
  obtain ⟨v₀,hv₀⟩ := p.hitX e s x y hx he hi
  have ha := p.rank_cut_both e s hs x y hx hy hi' hj
    ⟨_,p.cutR_mem e s hs x v₀,hv₀⟩
  have hd : finrank K A ≤ n := by unfold A n; omega
  have hn : n ≤ 1 := by unfold n; omega
  have hb : (p.onlyY s).ncard ≤ n := by unfold n; omega
  have hX (k) (hk : k ∈ s) (h0 : X k = 0) : k ∈ p.onlyY s := by
    have h1 : k ∉ p.activeX := fun h => hx k h h0
    exact ⟨hk,Classical.byContradiction (fun h2 =>
      ht hk ⟨fun t => Classical.byContradiction (fun h => h1 ⟨t,h⟩),h2⟩),h1⟩
  have hB (k) (hk : k ∈ p.onlyY s) : X k = 0 ∧ ∃ z ∈ A, z k ≠ 0 := by
    obtain ⟨u,hu⟩ := p.hitY e s x y hy he hk
    exact ⟨Classical.byContradiction (fun h => hk.2.2 ⟨x,h⟩),
      p.cut_both_hit e s hs x y hx hy hj (fun h => hk.2.2 h.2.1)
        _ (p.cutL_mem e s hs y u) (p.cutL_zero e s y u hi) hi' hu⟩
  obtain ⟨L,hL,hprod⟩ := small_product_space s X Y (p.onlyY s) A n hn hd hb hX hB
  obtain ⟨U,hU,hsmall,hlift⟩ := p.lift_error_space s L
  have hcard : finrank K (p.image s) + finrank K (p.rel s) = s.ncard := p.card_rel s
  have hc := p.stable_complement_bound s hs
  let r := e.τ ᵥ* d.V i.val
  have hread (v : Vec K) : p.readV e.τ v i = r ⬝ᵥ v := by
    unfold readV r
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,Matrix.dotProduct_mulVec]
  have hr : r ≠ 0 := by
    intro h0
    apply hv₀
    rw [rightCut,coordinateProjection_apply,Set.indicator_of_mem hi.1,Pi.mul_apply,hread,h0,
      zero_dotProduct,mul_zero]
  apply p.left_plane_kill len cap s (by omega) r hr U hU (by unfold n at hL; omega)
  intro v hv u
  rw [← p.synth_full_shift e x y j u v]
  apply hlift
  have hi0 : Y i = 0 := p.invisible hi.2.2 y
  have huA : coordinateProjection K s (p.shiftedU e x u j * Y) ∈ A :=
    ⟨⟨p.shifted_left_mem e s hs x y u j,by
      change coordinateProjection K s (p.shiftedU e x u j * Y) i = 0
      simp [hi.1,hi0]⟩,p.shifted_left_zero e s x y u hj hx⟩
  have hvi : p.shiftedV e y v j i = 0 := by
    change p.readV e.τ v i - (p.readV e.τ v j / p.readV p.r y j) * Y i = 0
    rw [hread,hv,hi0,mul_zero,sub_zero]
  let w := coordinateProjection K s (X * p.shiftedV e y v j)
  have hwi : w i = 0 := by simp [w,hi.1,hvi]
  have hw : w ∈ A := ⟨⟨p.shifted_right_mem e s hs x y v j,hwi⟩,
    p.shifted_right_zero e s x y v hj hy⟩
  apply hprod _ _ huA hw
  intro k hk hky
  have hyk : k ∉ p.activeY := fun h => hy k h hky
  have hxk : k ∈ p.activeX := Classical.byContradiction fun h =>
    ht hk ⟨fun t => Classical.byContradiction (fun h' => h ⟨t,h'⟩),hyk⟩
  have hwk : w k = 0 := by
    rcases hh with h | h
    · have hz : A = ⊥ := Submodule.finrank_eq_zero.mp (by unfold n at hd; omega)
      have : w = 0 := by simpa [hz] using hw
      rw [this]; rfl
    · exact p.onlyX_vanishes e s hs x y hx hy he hi hj h.1 h.2.2.2 w hw.1.1 hwi k ⟨hk,hxk,hyk⟩
  change coordinateProjection K s (X * p.shiftedV e y v j) k = 0 at hwk
  rw [coordinateProjection_apply, Set.indicator_of_mem hk,Pi.mul_apply] at hwk
  exact (mul_eq_zero.mp hwk).resolve_left (hx k hxk)

#print axioms one_x_kill
end Kernel21.D0.Pair
