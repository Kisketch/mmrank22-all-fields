import R21.SquareDifferentialSixCoordinates
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false


open Matrix
open scoped BigOperators

namespace SquareDifferentialLineSubstitution

variable {K Q S I T : Type*} [Field K] [Fintype Q] [Fintype S] [Fintype I]
  [DecidableEq Q] [Nonempty S]

/-- First-factor entries evaluated on the universal observation column. -/
noncomputable def firstReadPolynomial (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (i : I) (a : Fin 3) : MvPolynomial Q K :=
  ∑ q, MvPolynomial.C (alg.U i a q) * MvPolynomial.X q

/-- The unnormalized six-column square evaluation, with each monomial once. -/
noncomputable def actualPolynomial (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (label : T → I) : Matrix T (Fin 6) (MvPolynomial Q K) :=
  fun t j => ∑ a : Fin 3, ∑ b : Fin 3,
    if a ≤ b ∧ SquareDifferentialSixCoordinates.pairIndex a b = j then
      firstReadPolynomial alg (label t) a * firstReadPolynomial alg (label t) b
    else 0

/-- Substitute the affine coordinate line through the fixed observation. -/
noncomputable def coordinateLine (η : Q → K) (ξ : Q) :
    MvPolynomial Q K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C fun q =>
    Polynomial.C (η q) + (if q = ξ then Polynomial.X else 0)

theorem firstRead_basis_sum (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (η : Q → K) (i : I) (a : Fin 3) :
    SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i =
      ∑ q, alg.U i a q * η q := by
  rw [SquareDifferentialFirstRead.firstRead_basis_trace]
  simp [Matrix.trace, Matrix.mul_apply, mul_ite]

theorem coordinateLine_firstReadPolynomial
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K)
    (label : T → I) (ξ : Q) (t : T) (a : Fin 3) :
    coordinateLine η ξ (firstReadPolynomial alg (label t) a) =
      SquareDifferentialSixCoordinates.actualJet alg η label ξ t a := by
  unfold firstReadPolynomial
  rw [map_sum]
  simp only [map_mul, coordinateLine,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold SquareDifferentialSixCoordinates.actualJet
  rw [firstRead_basis_sum, Matrix.trace_mul_single, map_sum]
  simp [Polynomial.C_mul]

/-- The actual normalization uses the inverse unit on the first leg. -/
def squareScale (u : I → Kˣ) (i : I) : K :=
  (((u i)⁻¹ : Kˣ) : K) ^ 2

theorem squareScale_ne_zero (u : I → Kˣ) (i : I) : squareScale u i ≠ 0 :=
  pow_ne_zero _ (Units.ne_zero _)

theorem firstReadPolynomial_rescale
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (i : I) (a : Fin 3) :
    firstReadPolynomial (alg.rescale u) i a =
      MvPolynomial.C ((((u i)⁻¹ : Kˣ) : K)) * firstReadPolynomial alg i a := by
  unfold firstReadPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp [MMRank.ExactAlgorithm.rescale, MMRank.Coefficients.rescale, Units.smul_def,
    Matrix.smul_apply, mul_assoc]

theorem actualPolynomial_rescale
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (label : T → I)
    (t : T) (j : Fin 6) :
    actualPolynomial (alg.rescale u) label t j =
      MvPolynomial.C (squareScale u (label t)) * actualPolynomial alg label t j := by
  simp only [actualPolynomial, firstReadPolynomial_rescale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp [squareScale, pow_two, mul_assoc, mul_left_comm, mul_comm]

theorem eval_zero_coordinateLine (η : Q → K) (ξ : Q) (p : MvPolynomial Q K) :
    Polynomial.eval 0 (coordinateLine η ξ p) = MvPolynomial.eval η p := by
  change ((Polynomial.evalRingHom (0 : K)).comp (coordinateLine η ξ)) p = _
  rw [coordinateLine, MvPolynomial.comp_eval₂Hom, MvPolynomial.eval]
  congr 1
  ext c <;> simp
  by_cases h : c = ξ <;> simp [h]

section Split

variable {R F : Type*} [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]

/-- The same six columns after substituting an actual coordinate line. -/
theorem actualEval_eq_line
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q) (t : T) (j : Fin 6) :
    SquareDifferentialSixCoordinates.actualEval alg η label split ξ t (split j) =
      coordinateLine η ξ (actualPolynomial alg label t j) := by
  simp only [SquareDifferentialSixCoordinates.actualEval, SquareDifferentialSixCoordinates.evalBlock,
    SquareDifferentialSixCoordinates.evaluationColumn, actualPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> simp [coordinateLine_firstReadPolynomial]

/-- The rescaled actual rows are the unscaled polynomial rows on the line,
    multiplied by the square of the inverse unit of that label. -/
theorem actualEval_rescale_eq_line
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q) (t : T) (j : Fin 6) :
    SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ t (split j) =
      Polynomial.C (squareScale u (label t)) * coordinateLine η ξ (actualPolynomial alg label t j) := by
  rw [actualEval_eq_line, actualPolynomial_rescale, map_mul]
  simp [coordinateLine]

end Split

section Minors

variable {R F J : Type*} [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]
  [Fintype J] [DecidableEq J]

/-- A square minor on the line, including arbitrary selected rows and columns. -/
theorem actualEval_rescaled_minor
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q)
    (rows : J → T) (cols : J → Fin 6) :
    (Matrix.of fun i j =>
      SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
        (rows i) (split (cols j))).det =
      Polynomial.C (∏ i, squareScale u (label (rows i))) *
        coordinateLine η ξ ((actualPolynomial alg label).submatrix rows cols).det := by
  have hm : (Matrix.of fun i j =>
      SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
        (rows i) (split (cols j))) =
      Matrix.diagonal (fun i => Polynomial.C (squareScale u (label (rows i)))) *
        (((actualPolynomial alg label).submatrix rows cols).map (coordinateLine η ξ)) := by
    ext i j
    simp [actualEval_rescale_eq_line, Matrix.diagonal_mul]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal, map_prod, RingHom.map_det]
  rfl

/-- The value of a normalized minor on the base of any coordinate line. -/
theorem actualEval_rescaled_minor_basepoint
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q)
    (rows : J → T) (cols : J → Fin 6) :
    Polynomial.eval 0 (Matrix.of fun i j =>
      SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
        (rows i) (split (cols j))).det =
      (∏ i, squareScale u (label (rows i))) *
        MvPolynomial.eval η ((actualPolynomial alg label).submatrix rows cols).det := by
  rw [actualEval_rescaled_minor, Polynomial.eval_mul, Polynomial.eval_C, eval_zero_coordinateLine]

/-- Nonzero selected minors remain nonzero at the basepoint after normalization. -/
theorem actualEval_rescaled_minor_ne_zero
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q)
    (rows : J → T) (cols : J → Fin 6)
    (h : MvPolynomial.eval η ((actualPolynomial alg label).submatrix rows cols).det ≠ 0) :
    Polynomial.eval 0 (Matrix.of fun i j =>
      SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
        (rows i) (split (cols j))).det ≠ 0 := by
  rw [actualEval_rescaled_minor_basepoint]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => squareScale_ne_zero u (label (rows i))) h

/-- A vanishing polynomial minor remains zero after normalization and line substitution. -/
theorem actualEval_rescaled_minor_eq_zero
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I) (u : I → Kˣ) (η : Q → K)
    (label : T → I) (split : Fin 6 ≃ R ⊕ F) (ξ : Q)
    (rows : J → T) (cols : J → Fin 6)
    (h : ((actualPolynomial alg label).submatrix rows cols).det = 0) :
    (Matrix.of fun i j =>
      SquareDifferentialSixCoordinates.actualEval (alg.rescale u) η label split ξ
        (rows i) (split (cols j))).det = 0 := by
  rw [actualEval_rescaled_minor, h, map_zero, mul_zero]

end Minors

end SquareDifferentialLineSubstitution
