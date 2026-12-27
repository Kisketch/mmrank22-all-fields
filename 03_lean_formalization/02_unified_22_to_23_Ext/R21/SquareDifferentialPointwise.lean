import R21.SquareDifferentialFirstRead
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Coeff
set_option autoImplicit false


open Matrix Polynomial
open scoped BigOperators

namespace SquareDifferentialPointwise

variable {K A Q S I : Type*} [Field K] [Fintype A] [Fintype Q]
  [Fintype S] [Fintype I] [DecidableEq A] [DecidableEq Q] [Nonempty S]

set_option maxHeartbeats 2000000

/-- The coefficient of the formal first-order expansion of one summand. -/
theorem first_coefficient (a b c d e f : K) :
    (((Polynomial.C a + Polynomial.C b * Polynomial.X) *
      (Polynomial.C c + Polynomial.C d * Polynomial.X) *
      (Polynomial.C e + Polynomial.C f * Polynomial.X)) : K[X]).coeff 1 =
      b*c*e + a*d*e + a*c*f := by
  simp [add_mul, mul_add, mul_assoc]

/-- A pointwise first-order equation on the support implies the weighted
    first-order matrix equation used by the actual-conductor theorem. -/
theorem weighted_from_support
    (z w : I → K) (m n : I → A → K) (q dq : A → A → K)
    (pointwise : ∀ i, z i ≠ 0 →
      ∑ a, ∑ b, (dq a b * m i a * m i b + q a b * m i a * n i b) = 0) :
    ∑ i, ∑ a, ∑ b,
      (dq a b * (z i * w i * m i a * m i b) +
       q a b * (z i * w i * m i a * n i b)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz : z i = 0
  · simp [hz]
  · calc
      _ = (z i * w i) * (∑ a, ∑ b,
        (dq a b * m i a * m i b + q a b * m i a * n i b)) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ = 0 := by rw [pointwise i hz, mul_zero]

/-- Actual normalized conductor and supportwise first-order equations force
    all mixed coefficients to vanish. -/
theorem kernel_zero_from_supportwise_first_order
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hη : η ≠ 0) (hF : h.F = MMRank.coordinateHyperplane η)
    (z : I → K)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)
    (q : A → A → K) (dq : S × Q → A → A → K)
    (pointwise : ∀ (x : S × Q) i, z i ≠ 0 →
      ∑ a, ∑ b,
        (dq x a b * SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i *
          SquareDifferentialFirstRead.firstRead alg η (Pi.single b 1) i +
         q a b * SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i *
          trace (alg.U i * Matrix.single x.2 b (1 : K))) = 0) :
    ∀ a c, q a c = 0 := by
  apply SquareDifferentialFirstRead.kernel_zero_from_first_order_identity
    alg h η hη hF z hz z_nonzero q dq 
  intro x c
  exact weighted_from_support z (fun i => alg.W i x.1 c)
    (fun i a => SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i)
    (fun i b => trace (alg.U i * Matrix.single x.2 b (1 : K))) q (dq x)
    (pointwise x)

end SquareDifferentialPointwise
