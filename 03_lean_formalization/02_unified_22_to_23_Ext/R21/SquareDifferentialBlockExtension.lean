import R21.SquareDifferentialCramerBasepoint
import Mathlib.Tactic.Ring
set_option autoImplicit false


open Matrix Polynomial
open scoped BigOperators

namespace SquareDifferentialBlockExtension

variable {K R F T X : Type*} [Field K] [Fintype R] [Fintype F]
  [DecidableEq R] [DecidableEq F]

set_option maxHeartbeats 2000000

/-- Aggregate all free-coordinate columns using one fixed basepoint vector. -/
noncomputable def aggregate {V : Type*} (Cmat : Matrix V F K[X]) (qfree : F → K) : V → K[X] :=
  Cmat.mulVec (fun j => C (qfree j))

/-- A fixed basepoint free vector determines one polynomial kernel family.
    The given bordered determinants control every non-pivot row. -/
theorem normalized_block_extension
    (B : X → Matrix R R K[X]) (Cmat : X → Matrix R F K[X])
    (E : X → Matrix T R K[X]) (D : X → Matrix T F K[X])
    (qp : R → K) (qfree : F → K) (δ : K) (hδ : δ ≠ 0)
    (det_at_zero : ∀ x, eval 0 (B x).det = δ)
    (base_eq : ∀ x,
      ((B x).map (eval 0)).mulVec qp + ((Cmat x).map (eval 0)).mulVec qfree = 0)
    (bordered : ∀ x t,
      (Matrix.fromBlocks (B x)
        (show Matrix R Unit K[X] from fun i _ => aggregate (Cmat x) qfree i)
        (show Matrix Unit R K[X] from fun _ j => E x t j)
        (show Matrix Unit Unit K[X] from fun _ _ => aggregate (D x) qfree t)).det = 0) :
    ∃ p : X → R → K[X], ∃ f : X → F → K[X],
      (∀ x i, (∑ j, B x i j * p x j) + (∑ j, Cmat x i j * f x j) = 0) ∧
      (∀ x t, (∑ j, E x t j * p x j) + (∑ j, D x t j * f x j) = 0) ∧
      (∀ x i, eval 0 (p x i) = qp i) ∧
      (∀ x j, eval 0 (f x j) = qfree j) := by
  let c : X → R → K[X] := fun x => aggregate (Cmat x) qfree
  let d : X → T → K[X] := fun x => aggregate (D x) qfree
  let scale : K[X] := C δ⁻¹
  let p : X → R → K[X] := fun x j => scale * (-(B x).adjugate.mulVec (c x) j)
  let f : X → F → K[X] := fun x j => scale * (B x).det * C (qfree j)
  refine ⟨p, f, ?_, ?_, ?_, ?_⟩
  · intro x i
    have hd : (B x).det ≠ 0 := by
      intro hz
      have := det_at_zero x
      rw [hz, eval_zero] at this
      exact hδ this.symm
    have h := (SquareDifferentialCramer.all_rows_polynomial_kernel (B x) (c x)
      (E x) (d x) hd (bordered x)).1
    have hi := congrFun h i
    change (∑ j, B x i j * (-(B x).adjugate.mulVec (c x) j)) +
      (B x).det * c x i = 0 at hi
    change (∑ j, B x i j * (scale * (-(B x).adjugate.mulVec (c x) j))) +
      (∑ j, Cmat x i j * (scale * (B x).det * C (qfree j))) = 0
    have hc : c x i = ∑ j, Cmat x i j * C (qfree j) := rfl
    rw [hc] at hi
    simp only [Finset.mul_sum] at hi
    calc
      _ = scale * ((∑ j, B x i j * (-(B x).adjugate.mulVec (c x) j)) +
          (∑ j, (B x).det * (Cmat x i j * C (qfree j)))) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ = 0 := by rw [hi, mul_zero]
  · intro x t
    have hd : (B x).det ≠ 0 := by
      intro hz
      have := det_at_zero x
      rw [hz, eval_zero] at this
      exact hδ this.symm
    have hi := (SquareDifferentialCramer.all_rows_polynomial_kernel (B x) (c x)
      (E x) (d x) hd (bordered x)).2 t
    have hc : d x t = ∑ j, D x t j * C (qfree j) := rfl
    rw [hc, Finset.sum_mul] at hi
    change (∑ j, E x t j * (scale * (-(B x).adjugate.mulVec (c x) j))) +
      (∑ j, D x t j * (scale * (B x).det * C (qfree j))) = 0
    calc
      _ = scale * ((∑ j, E x t j * (-(B x).adjugate.mulVec (c x) j)) +
          (∑ j, (D x t j * C (qfree j)) * (B x).det)) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ = 0 := by rw [hi, mul_zero]
  · intro x i
    have hv : (fun i => eval 0 (c x i)) = ((Cmat x).map (eval 0)).mulVec qfree := by
      funext i
      change (evalRingHom (0 : K)) (∑ j, Cmat x i j * C (qfree j)) =
        ∑ j, eval 0 (Cmat x i j) * qfree j
      simp only [map_sum, map_mul]
      change (∑ j, eval 0 (Cmat x i j) * eval 0 (C (qfree j))) = _
      simp only [eval_C]
    have hbase : ((B x).map (eval 0)).mulVec qp + (fun i => eval 0 (c x i)) = 0 := by
      rw [hv]
      exact base_eq x
    have hp := SquareDifferentialCramerBasepoint.polynomial_pivot_at_zero (B x) (c x) qp hbase i
    change eval 0 (scale * (-(B x).adjugate.mulVec (c x) i)) = qp i
    simp only [scale, eval_mul, eval_C, hp, det_at_zero]
    exact inv_mul_cancel_left₀ hδ (qp i)
  · intro x j
    change eval 0 (scale * (B x).det * C (qfree j)) = qfree j
    simp only [scale, eval_mul, eval_C, det_at_zero]
    rw [inv_mul_cancel₀ hδ, one_mul]

end SquareDifferentialBlockExtension
