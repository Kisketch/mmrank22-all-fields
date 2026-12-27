import R21.GOneRelation
import MMRank.CrossTestRelations

set_option autoImplicit false

open MMRank Matrix
open scoped Classical BigOperators

namespace D4R21

/-- Every coordinate of a zero row of a supported test gives a relation
among the second factors. The same relation generator works in all coordinates. -/
theorem supported_test_zero_row_factors_through_relation
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (C : Matrix (Fin 3) (Fin 3) K)
    (hC : C ∈ alg.toCoefficients.supportedTests G)
    (y : Fin 3 → K) (hy : y ᵥ* C = 0)
    (lambda : G → K)
    (hrel : ∀ b : G → K,
      (∑ i : G, b i • alg.V i.val) = 0 ↔ ∃ k : K, k • lambda = b) :
    ∃ g : Fin 3 → K, ∀ i : G,
      alg.toCoefficients.gamma C i.val • (y ᵥ* alg.U i.val) = lambda i • g := by
  classical
  let b (q : Fin 3) (i : G) : K :=
    alg.toCoefficients.gamma C i.val * (y ᵥ* alg.U i.val) q
  have hsum (q : Fin 3) : (∑ i : G, b q i • alg.V i.val) = 0 := by
    have hproj := alg.supported_test_projection_formula G C hC y (Pi.single q 1)
    rw [hy] at hproj
    have hzero :
        vecMulVec (Pi.single q (1 : K)) (0 : Fin 3 → K) = 0 := by
      apply Matrix.ext
      intro a s
      simp [vecMulVec_apply]
    rw [hzero] at hproj
    simpa only [b, single_dotProduct, one_mul] using hproj.symm
  have hcoeff (q : Fin 3) : ∃ k : K, k • lambda = b q :=
    (hrel (b q)).mp (hsum q)
  choose g hg using hcoeff
  refine ⟨g, ?_⟩
  intro i
  funext q
  have hcoord := congrFun (hg q) i
  change g q * lambda i = b q i at hcoord
  change b q i = lambda i * g q
  exact hcoord.symm.trans (mul_comm (g q) (lambda i))

/-- The G.5 zero-row identity for a rank-one test axis. -/
theorem supported_axis_zero_row_factors_through_relation
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (x f y : Fin 3 → K)
    (hC : vecMulVec x f ∈ alg.toCoefficients.supportedTests G)
    (hy : y ⬝ᵥ x = 0)
    (lambda : G → K)
    (hrel : ∀ b : G → K,
      (∑ i : G, b i • alg.V i.val) = 0 ↔ ∃ k : K, k • lambda = b) :
    ∃ g : Fin 3 → K, ∀ i : G,
      alg.toCoefficients.gamma (vecMulVec x f) i.val • (y ᵥ* alg.U i.val) =
        lambda i • g := by
  have hrow : y ᵥ* vecMulVec x f = 0 := by
    rw [vecMul_vecMulVec, hy, zero_smul]
  exact supported_test_zero_row_factors_through_relation
    alg G (vecMulVec x f) hC y hrow lambda hrel

#print axioms supported_axis_zero_row_factors_through_relation

end D4R21
