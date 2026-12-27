import R21.D0Remaining3
import R21.D0Two
set_option autoImplicit false
open Matrix Module MMRank
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem actual_delta_two (len : Fintype.card I = 21)
    (h : (p.ZX ∩ p.ZY).ncard = 2) : max p.ZX.ncard p.ZY.ncard = 4 := by
  have hx := p.actual_ZX_bound len
  have hy := p.actual_ZY_bound len
  have hr := p.delta_two_transfer len (actual_every_Y len) h
  omega

def remaining16 : List (Nat × Nat × Nat) :=
  [(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,2,2),(1,2,3),(1,2,4),(1,3,3),(1,3,4),(1,4,4),
   (2,2,4),(2,3,4),(2,4,4),(3,3,3),(3,3,4),(3,4,4)]

theorem remaining16_count : remaining16.length = 16 ∧ remaining16.Nodup := by decide

theorem actual_remaining16 (len : Fintype.card I = 21) :
    ((p.ZX ∩ p.ZY).ncard, min p.ZX.ncard p.ZY.ncard, max p.ZX.ncard p.ZY.ncard) ∈
      remaining16 := by
  have h : ∀ t ∈ remaining19, (t.1 = 2 → t.2.2 = 4) → t ∈ remaining16 := by decide
  exact h _ (p.actual_remaining19 len) (p.actual_delta_two len)

#print axioms actual_delta_two
#print axioms remaining16_count
#print axioms actual_remaining16
end Kernel21.D0.Pair
