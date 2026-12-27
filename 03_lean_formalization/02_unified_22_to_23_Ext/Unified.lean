import Rank333Unified
import MMRank
import VerifyLaderman
import VerifyUnified
import Bound33a
import Bridge
set_option autoImplicit false
open scoped BigOperators

theorem rank333_in_22_23 (K : Type*) [Field K] :
    (∀ {I : Type*} [Fintype I]
      (a b : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
      (W : I → Matrix (Fin 3) (Fin 3) K),
      (∀ A B : Matrix (Fin 3) (Fin 3) K, A * B = ∑ i, (a i A * b i B) • W i) →
      22 ≤ Fintype.card I) ∧
    (∃ (a b : Fin 23 → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
      (W : Fin 23 → Matrix (Fin 3) (Fin 3) K),
      (∀ A B : Matrix (Fin 3) (Fin 3) K, A * B = ∑ i, (a i A * b i B) • W i)) := by
  exact ⟨fun {I} _ a b W h => bilinearLengthAtLeast22 K I a b W h,
    (Rank333Unified.rank333_in_21_22_23.{_,0} K).2⟩

#print axioms noExact21
#print axioms bilinearLengthAtLeast22
#print axioms rank333_in_22_23
#check @rank333_in_22_23
