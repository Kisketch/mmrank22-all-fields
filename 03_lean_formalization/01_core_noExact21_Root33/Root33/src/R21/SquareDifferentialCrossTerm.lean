import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false


open scoped BigOperators

namespace SquareDifferentialCrossTerm

variable {K I A : Type*} [Field K] [Fintype I] [Fintype A] [DecidableEq A]

/-- The finite coefficient extraction underlying the square differential:
the old quadratic term vanishes and the mixed true-product reads isolate one
coordinate of the resulting matrix equation. -/
theorem coefficient_elimination
    (z w : I → K) (m n : I → A → K) (q dq : A → A → K)
    (B : A → K) (c : A)
    (old : ∀ a b, ∑ i, z i * w i * m i a * m i b = 0)
    (cross : ∀ a b, ∑ i, z i * w i * m i a * n i b = if b = c then B a else 0)
    (differentiated :
      ∑ i, ∑ a, ∑ b,
        (dq a b * (z i * w i * m i a * m i b) +
         q a b * (z i * w i * m i a * n i b)) = 0) :
    ∑ a, q a c * B a = 0 := by
  have rearranged :
      ∑ a, ∑ b, (dq a b * (∑ i, z i * w i * m i a * m i b) +
        q a b * (∑ i, z i * w i * m i a * n i b)) = 0 := by
    calc
      _ = ∑ i, ∑ a, ∑ b,
        (dq a b * (z i * w i * m i a * m i b) +
         q a b * (z i * w i * m i a * n i b)) := by
           simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
           trans ∑ a, ∑ i, ∑ b,
             (dq a b * (z i * w i * m i a * m i b) +
              q a b * (z i * w i * m i a * n i b))
           · apply Finset.sum_congr rfl
             intro a _
             exact Finset.sum_comm
           · exact Finset.sum_comm
      _ = 0 := differentiated
  simp only [old, mul_zero, cross, zero_add] at rearranged
  simpa [mul_ite] using rearranged

end SquareDifferentialCrossTerm
