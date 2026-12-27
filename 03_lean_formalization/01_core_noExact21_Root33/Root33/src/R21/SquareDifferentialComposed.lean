import R21.SquareDifferentialKernel
import R21.SquareDifferentialActualReads
set_option autoImplicit false


open Matrix
open scoped BigOperators

namespace SquareDifferentialComposed

variable {K A Q S I X : Type*} [Field K] [Fintype A] [Fintype Q]
  [Fintype S] [Fintype I] [DecidableEq A]

/-- Conditional bridge from an actual exact algorithm and coefficient
    representatives to the vanishing of the mixed coefficient kernel. -/
theorem kernel_zero_from_actual_algorithm
    (alg : MMRank.ExactAlgorithm K A Q S I)
    (obs : A → Matrix Q A K) (direction : X → A → Matrix Q A K)
    (repr : A → Matrix S Q K) (out : X → S)
    (m : I → A → K) (n : X → I → A → K) (z : I → K)
    (q : A → A → K) (dq : X → A → A → K) (B : A → X → K)

    (alpha_obs : ∀ i b, trace (alg.U i * obs b) = m i b)
    (alpha_dir : ∀ x i b, trace (alg.U i * direction x b) = n x i b)
    (beta : ∀ i a, trace (alg.V i * repr a) = z i * m i a)
    (killed : ∀ a b, repr a * obs b = 0)
    (mixed_form : ∀ x c a b, (repr a * direction x b) (out x) c =
      if b = c then B a x else 0)
    (readout_injective : Function.Injective (fun v : A → K =>
      fun x => ∑ a, v a * B a x))
    (differentiated : ∀ x c,
      ∑ i, ∑ a, ∑ b,
        (dq x a b * (z i * alg.W i (out x) c * m i a * m i b) +
         q a b * (z i * alg.W i (out x) c * m i a * n x i b)) = 0) :
    ∀ a c, q a c = 0 := by
  apply SquareDifferentialKernel.quadratic_kernel_zero z
    (fun i x c => alg.W i (out x) c) m n q dq B readout_injective
  · intro x c a b
    have h := congrArg (fun M : Matrix S A K => M (out x) c)
      (SquareDifferentialActualReads.old_read_from_exact alg obs repr m z alpha_obs beta killed a b)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      mul_comm, mul_left_comm, mul_assoc] using h
  · intro x c a b
    have h := congrArg (fun M : Matrix S A K => M (out x) c)
      (SquareDifferentialActualReads.mixed_read_from_exact alg (direction x) repr m (n x) z
        (alpha_dir x) beta a b)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mixed_form,
      mul_comm, mul_left_comm, mul_assoc] using h
  · exact differentiated

end SquareDifferentialComposed
