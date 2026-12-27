import R21.SquareDifferentialCramer
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false


open Matrix Polynomial
open scoped BigOperators

namespace SquareDifferentialCramerBasepoint

variable {K R : Type*} [Field K] [Fintype R] [DecidableEq R]

/-- If a basepoint kernel is normalized to have free coordinate one,
    the adjugate solution has that same kernel as its constant term up to
    the pivot determinant. -/
theorem pivot_basepoint (B : Matrix R R K) (c q : R → K)
    (hq : B.mulVec q + c = 0) :
    (fun j => -(B.adjugate.mulVec c) j) = B.det • q := by
  have hc : c = -(B.mulVec q) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm] using hq
  rw [hc]
  have h : B.adjugate.mulVec (B.mulVec q) = B.det • q := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa only [Matrix.mulVec_neg, Pi.neg_apply, neg_neg] using h

/-- Evaluating the polynomial adjugate construction at zero yields the
    determinant-scaled chosen basepoint solution. -/
theorem polynomial_pivot_at_zero (B : Matrix R R K[X]) (c : R → K[X]) (q : R → K)
    (hq : ((B.map (eval 0)).mulVec q) + (fun i => eval 0 (c i)) = 0) (j : R) :
    eval 0 (-(B.adjugate.mulVec c) j) = eval 0 B.det * q j := by
  let f := evalRingHom (0 : K)
  have hp := congrFun (pivot_basepoint (B.map (eval 0)) (fun i => eval 0 (c i)) q hq) j
  have ha : (B.map (eval 0)).adjugate = B.adjugate.map (eval 0) := by
    have hh := f.map_adjugate B
    simpa [f, RingHom.mapMatrix_apply] using hh.symm
  have hd : (B.map (eval 0)).det = eval 0 B.det := by
    have hh := f.map_det B
    simpa [f, RingHom.mapMatrix_apply] using hh.symm
  simp only [ha, hd, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hp
  change f (-(∑ x, B.adjugate j x * c x)) = eval 0 B.det * q j
  simp only [map_neg, map_sum, map_mul]
  exact hp

end SquareDifferentialCramerBasepoint
