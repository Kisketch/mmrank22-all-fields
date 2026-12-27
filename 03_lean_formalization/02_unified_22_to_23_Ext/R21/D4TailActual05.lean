import R21.D4TailBase05
import R21.D0Joint05

set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I}

theorem realize_final05 [Infinite K] (p : Pair d) (e : p.Frame)
    (len : Fintype.card I = 21) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    Nonempty (Kernel21.D0.FinalSpace K (↥(p.darkᶜ))) := by
  classical
  let P := p.left12 e x
  let Q := p.right12 e y
  let R := p.relations12 x y
  let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
  let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
  have hDark : p.dark.ncard = 3 := by
    rw [← p.count_dark, p.actual_three len]
  obtain ⟨hProjectionX, hProjectionY⟩ := p.two_projections05 e len x y hx hy hX hY
  have hAxes : X ≤ P ⊓ Q ∧ Y ≤ P ⊓ Q :=
    p.shared_axes05 e len x y hx hy hX hY hProjectionX hProjectionY
  obtain ⟨rankR, rankP, rankQ, _, _⟩ :=
    p.normalized_dimensions e len (actual_every_Y len) x y hx hy hDark hX hY
  obtain ⟨rankX, rankY⟩ := p.active_pure_dims len x y hx hy
  obtain ⟨_, _, _, hSum, rankD⟩ := p.remaining_four e len x y hx hy hX hY
  change P ⊔ Q = R at hSum
  have rankV : finrank K ↥(X ⊔ Y) = 3 :=
    (p.last_dimensions e len x y hx hy hX hY).2.1
  have hPure := p.pure12 e x y hx hy hDark hX hY
  have hOneP : (1 : ↥(p.darkᶜ) → K) ∈ P := hPure.2.2.1 hPure.1
  have hOneQ : (1 : ↥(p.darkᶜ) → K) ∈ Q := hPure.2.2.2.1 hPure.2.1
  have hRelations : R ≤ P * Q := by
    rw [← hSum]
    apply sup_le
    · intro a ha
      simpa only [mul_one] using Submodule.mul_mem_mul ha hOneQ
    · intro b hb
      simpa only [one_mul] using Submodule.mul_mem_mul hOneP hb
  have hTotal : P * Q = ⊤ := by
    have hGenerate : R ⊔ P * Q = ⊤ := p.generate12 e x y hx hy hDark hX hY
    rwa [sup_eq_right.mpr hRelations] at hGenerate
  refine ⟨{
    P := P
    Q := Q
    R := R
    X := X
    Y := Y
    card := p.twelve_active len hDark
    rp := rankP
    rq := rankQ
    rr := rankR
    rx := rankX
    ry := rankY
    rv := rankV
    hd := rankD
    hx := hPure.1
    hy := hPure.2.1
    xd := hAxes.1
    yd := hAxes.2
    sum := hSum
    left := ?_
    right := ?_
    total := hTotal
    sx := p.active_support_X len x hx
    sy := p.active_support_Y len y hy }⟩
  · exact Submodule.mul_le.mpr hPure.2.2.2.2.1
  · exact Submodule.mul_le.mpr (fun a ha b hb => hPure.2.2.2.2.2 b hb a ha)

#print axioms realize_final05
end Kernel21.D0.Pair
