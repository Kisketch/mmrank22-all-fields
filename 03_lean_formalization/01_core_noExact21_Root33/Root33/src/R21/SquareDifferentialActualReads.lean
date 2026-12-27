import MMRank.Algorithm
set_option autoImplicit false


open Matrix
open scoped BigOperators

namespace SquareDifferentialActualReads

variable {K P Q S I A : Type*} [Field K]
  [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- Exact multiplication turns the conductor coefficient equations into
    the old-term zero matrix.  The representative and its zero product
    are explicit inputs; no conclusion about a quadratic kernel is assumed. -/
theorem old_read_from_exact
    (alg : MMRank.ExactAlgorithm K P Q S I)
    (obs : A → Matrix Q P K) (repr : A → Matrix S Q K)
    (m : I → A → K) (z : I → K)
    (alpha : ∀ i b, trace (alg.U i * obs b) = m i b)
    (beta : ∀ i a, trace (alg.V i * repr a) = z i * m i a)
    (killed : ∀ a b, repr a * obs b = 0) (a b : A) :
    ∑ i, (z i * m i a * m i b) • alg.W i = 0 := by
  calc
    _ = repr a * obs b := by
      simpa only [MMRank.Coefficients.evaluate, alpha, beta, mul_comm, mul_left_comm,
        mul_assoc] using (alg.exact_formula (obs b) (repr a)).symm
    _ = 0 := killed a b

/-- The corresponding mixed read is the actual matrix product, rather
    than a formal reassertion of its coordinate expression. -/
theorem mixed_read_from_exact
    (alg : MMRank.ExactAlgorithm K P Q S I)
    (direction : A → Matrix Q P K) (repr : A → Matrix S Q K)
    (m n : I → A → K) (z : I → K)
    (alpha : ∀ i b, trace (alg.U i * direction b) = n i b)
    (beta : ∀ i a, trace (alg.V i * repr a) = z i * m i a)
    (a b : A) :
    ∑ i, (z i * m i a * n i b) • alg.W i = repr a * direction b := by
  simpa only [MMRank.Coefficients.evaluate, alpha, beta, mul_comm, mul_left_comm,
    mul_assoc] using (alg.exact_formula (direction b) (repr a)).symm

end SquareDifferentialActualReads
