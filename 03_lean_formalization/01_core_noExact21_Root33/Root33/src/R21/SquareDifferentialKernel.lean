import R21.SquareDifferentialCrossTerm
set_option autoImplicit false


open scoped BigOperators

namespace SquareDifferentialKernel

variable {K I A X : Type*} [Field K] [Fintype I] [Fintype A] [DecidableEq A]

/-- Applying the scalar cross-term lemma at every output coordinate and
    using injectivity of the actual readout map kills the full mixed coefficient kernel. -/
theorem quadratic_kernel_zero
    (z : I → K) (w : I → X → A → K) (m : I → A → K) (n : X → I → A → K)
    (q : A → A → K) (dq : X → A → A → K) (B : A → X → K)
    (readout_injective : Function.Injective (fun v : A → K =>
      fun x => ∑ a, v a * B a x))
    (old : ∀ x c a b, ∑ i, z i * w i x c * m i a * m i b = 0)
    (cross : ∀ x c a b, ∑ i, z i * w i x c * m i a * n x i b =
      if b = c then B a x else 0)
    (differentiated : ∀ x c,
      ∑ i, ∑ a, ∑ b,
        (dq x a b * (z i * w i x c * m i a * m i b) +
         q a b * (z i * w i x c * m i a * n x i b)) = 0) :
    ∀ a c, q a c = 0 := by
  intro a c
  have hz : (fun b => q b c) = (fun _ => 0) := by
    apply readout_injective
    funext x
    simpa using SquareDifferentialCrossTerm.coefficient_elimination z (fun i => w i x c)
      m (n x) q (dq x) (fun b => B b x) c (old x c) (cross x c)
      (differentiated x c)
  exact congrFun hz a

end SquareDifferentialKernel
