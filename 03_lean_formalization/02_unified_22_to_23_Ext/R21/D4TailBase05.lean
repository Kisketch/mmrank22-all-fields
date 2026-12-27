import R21.D4SixDual05
import R21.D4SixSpan05b
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0

structure FinalSpace (K J : Type*) [Field K] [Fintype J] where
  P : Submodule K (J → K)
  Q : Submodule K (J → K)
  R : Submodule K (J → K)
  X : Submodule K (J → K)
  Y : Submodule K (J → K)
  card : Fintype.card J = 12
  rp : finrank K P = 5
  rq : finrank K Q = 5
  rr : finrank K R = 6
  rx : finrank K X = 2
  ry : finrank K Y = 2
  rv : finrank K ↥(X ⊔ Y) = 3
  hd : finrank K ↥(P ⊓ Q) = 4
  hx : (1 : J → K) ∈ X
  hy : (1 : J → K) ∈ Y
  xd : X ≤ P ⊓ Q
  yd : Y ≤ P ⊓ Q
  sum : P ⊔ Q = R
  left : X * Q ≤ R
  right : P * Y ≤ R
  total : P * Q = ⊤
  sx : ∀ w ∈ X, w ≠ 0 → 4 ≤ {i | w i ≠ 0}.ncard
  sy : ∀ w ∈ Y, w ≠ 0 → 4 ≤ {i | w i ≠ 0}.ncard

namespace FinalSpace
variable {K J : Type*} [Field K] [Fintype J] (C : FinalSpace K J)

def D := C.P ⊓ C.Q
def V := C.X ⊔ C.Y

theorem vp : C.V ≤ C.D := sup_le C.xd C.yd
theorem pR : C.P ≤ C.R := le_sup_left.trans C.sum.le
theorem qR : C.Q ≤ C.R := le_sup_right.trans C.sum.le

def flip : FinalSpace K J where
  P := C.Q
  Q := C.P
  R := C.R
  X := C.Y
  Y := C.X
  card := C.card
  rp := C.rq
  rq := C.rp
  rr := C.rr
  rx := C.ry
  ry := C.rx
  rv := by rw [sup_comm]; exact C.rv
  hd := by rw [inf_comm]; exact C.hd
  hx := C.hy
  hy := C.hx
  xd := by rw [inf_comm]; exact C.yd
  yd := by rw [inf_comm]; exact C.xd
  sum := by rw [sup_comm];exact C.sum
  left := by rw [mul_comm]; exact C.right
  right := by rw [mul_comm]; exact C.left
  total := by rw [mul_comm]; exact C.total
  sx := C.sy
  sy := C.sx

#print axioms flip
end FinalSpace
end Kernel21.D0
