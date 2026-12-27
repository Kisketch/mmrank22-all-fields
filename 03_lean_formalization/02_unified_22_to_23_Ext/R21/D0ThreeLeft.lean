import R21.D1Final
import R21.D0TwoFinal
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem actual_no_two (len : Fintype.card I = 21) : (p.ZX ∩ p.ZY).ncard ≠ 2 :=
  p.two_transfer len (actual_W_planes len) (actual_every_Y len)

def remaining3 : List (Nat × Nat × Nat) := [(3,3,3),(3,3,4),(3,4,4)]

theorem actual_remaining3 (len : Fintype.card I = 21) :
    ((p.ZX ∩ p.ZY).ncard, min p.ZX.ncard p.ZY.ncard, max p.ZX.ncard p.ZY.ncard) ∈
      remaining3 := by
  have h : ∀ t ∈ remaining6, t.1 ≠ 2 → t ∈ remaining3 := by decide
  exact h _ (p.actual_remaining6 len) (p.actual_no_two len)

theorem actual_three (len : Fintype.card I = 21) : (p.ZX ∩ p.ZY).ncard = 3 := by
  have := p.actual_no_one len
  have h := p.actual_no_two len
  have hd := p.actual_dark_range len
  omega

#print axioms actual_no_two
#print axioms actual_remaining3
#print axioms actual_three
end Kernel21.D0.Pair
