import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.FieldTheory.RatFunc.Basic
set_option autoImplicit false


open Matrix Polynomial

namespace SquareDifferentialCramer

variable {K R : Type*} [Field K] [Fintype R] [DecidableEq R]

/-- The adjugate clears the pivot equations over the polynomial ring. -/
theorem pivot_clearing (B : Matrix R R K[X]) (v : R → K[X]) :
    B.mulVec (B.adjugate.mulVec v) = B.det • v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Over a field, a vanishing bordered determinant forces the adjugate
    residual identity when the pivot is invertible. -/
theorem bordered_row_over_field (B : Matrix R R K) [Invertible B]
    (c u : R → K) (d : K) (hdet : B.det ≠ 0)
    (h : (Matrix.fromBlocks B (show Matrix R Unit K from fun i _ => c i)
      (show Matrix Unit R K from fun _ j => u j)
      (show Matrix Unit Unit K from fun _ _ => d)).det = 0) :
    B.det * d = ∑ j, u j * (B.adjugate.mulVec c) j := by
  let C : Matrix R Unit K := fun i _ => c i
  let U : Matrix Unit R K := fun _ j => u j
  let D : Matrix Unit Unit K := fun _ _ => d
  have hs : (Matrix.fromBlocks B C U D).det = 0 := h
  rw [Matrix.det_fromBlocks₁₁] at hs
  have hz : (D - U * ⅟B * C).det = 0 := (mul_eq_zero.mp hs).resolve_left hdet
  simp only [Matrix.det_unique, Matrix.sub_apply] at hz
  letI : Invertible B.det := invertibleOfNonzero hdet
  rw [Matrix.invOf_eq] at hz
  change d - ∑ j, (∑ i, u i * (⅟(B.det) * B.adjugate i j)) * c j = 0 at hz
  have hd := sub_eq_zero.mp hz
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [invOf_eq_inv]
  field_simp

/-- A bordered determinant gives the residual identity over any ring that
    embeds in a field, without assuming the original pivot is a unit. -/
theorem bordered_row_via_field {D F : Type*} [CommRing D] [Field F]
    (f : D →+* F) (hf : Function.Injective f) (B : Matrix R R D) (c u : R → D) (d : D)
    (hdet : B.det ≠ 0)
    (h : (Matrix.fromBlocks B (show Matrix R Unit D from fun i _ => c i)
      (show Matrix Unit R D from fun _ j => u j)
      (show Matrix Unit Unit D from fun _ _ => d)).det = 0) :
    B.det * d = ∑ j, u j * (B.adjugate.mulVec c) j := by
  let Bf := B.map f
  have hdetf : Bf.det ≠ 0 := by
    intro hz
    apply hdet
    apply hf
    rw [f.map_det, f.mapMatrix_apply]
    simpa [Bf] using hz
  letI : Invertible Bf := (Matrix.isUnit_iff_isUnit_det Bf).mpr (isUnit_iff_ne_zero.mpr hdetf) |>.invertible
  have hm := congrArg f h
  simp only [map_zero, RingHom.map_det] at hm
  have hfield : (Matrix.fromBlocks Bf (show Matrix R Unit F from fun i _ => f (c i))
      (show Matrix Unit R F from fun _ j => f (u j))
      (show Matrix Unit Unit F from fun _ _ => f d)).det = 0 := by
    have heq : (f.mapMatrix (Matrix.fromBlocks B (show Matrix R Unit D from fun i _ => c i)
        (show Matrix Unit R D from fun _ j => u j) (show Matrix Unit Unit D from fun _ _ => d))) =
        Matrix.fromBlocks Bf (show Matrix R Unit F from fun i _ => f (c i))
        (show Matrix Unit R F from fun _ j => f (u j)) (show Matrix Unit Unit F from fun _ _ => f d) := by
      ext (i|i) (j|j) <;> rfl
    rwa [heq] at hm
  have hres := bordered_row_over_field Bf (fun i => f (c i)) (fun i => f (u i)) (f d) hdetf hfield
  apply hf
  have hadj : Bf.adjugate = B.adjugate.map f := by
    rw [← f.mapMatrix_apply, f.map_adjugate, f.mapMatrix_apply]
  have hBdet : Bf.det = f B.det := by
    rw [f.map_det, f.mapMatrix_apply]
  simp only [map_mul, map_sum, hBdet, hadj, Matrix.mulVec, dotProduct, Matrix.map_apply] at hres ⊢
  exact hres

/-- A single adjugate vector satisfies every pivot and extra row when all
    bordered determinants vanish.  The ring need only embed in a field. -/
theorem all_rows_kernel_via_field {D F T : Type*} [CommRing D] [Field F]
    (f : D →+* F) (hf : Function.Injective f) (B : Matrix R R D) (c : R → D)
    (extra : T → R → D) (d : T → D) (hdet : B.det ≠ 0)
    (h : ∀ t, (Matrix.fromBlocks B (show Matrix R Unit D from fun i _ => c i)
      (show Matrix Unit R D from fun _ j => extra t j)
      (show Matrix Unit Unit D from fun _ _ => d t)).det = 0) :
    B.mulVec (fun j => -(B.adjugate.mulVec c) j) + B.det • c = 0 ∧
      ∀ t, (∑ j, extra t j * (-(B.adjugate.mulVec c) j)) + d t * B.det = 0 := by
  constructor
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    have hv : B.mulVec (B.adjugate.mulVec c) = B.det • c := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]
    ring
  · intro t
    have ht := bordered_row_via_field f hf B c (extra t) (d t) hdet (h t)
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [← ht]
    ring

/-- Polynomial specialization: a nonzero pivot determinant and vanishing
    bordered determinants give one polynomial vector satisfying all rows. -/
theorem all_rows_polynomial_kernel {T : Type*}
    (B : Matrix R R K[X]) (c : R → K[X]) (extra : T → R → K[X])
    (d : T → K[X]) (hdet : B.det ≠ 0)
    (h : ∀ t, (Matrix.fromBlocks B (show Matrix R Unit K[X] from fun i _ => c i)
      (show Matrix Unit R K[X] from fun _ j => extra t j)
      (show Matrix Unit Unit K[X] from fun _ _ => d t)).det = 0) :
    B.mulVec (fun j => -(B.adjugate.mulVec c) j) + B.det • c = 0 ∧
      ∀ t, (∑ j, extra t j * (-(B.adjugate.mulVec c) j)) + d t * B.det = 0 := by
  exact all_rows_kernel_via_field (algebraMap K[X] (RatFunc K))
    (RatFunc.algebraMap_injective K) B c extra d hdet h

end SquareDifferentialCramer
