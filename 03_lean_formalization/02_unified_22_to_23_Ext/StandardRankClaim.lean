import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
open scoped BigOperators
universe u

def StandardRankClaim (K : Type u) [Field K] : Prop :=
  ¬ ∃ left right out : Fin 21 → Matrix (Fin 3) (Fin 3) K,
    ∀ a b : Matrix (Fin 3) (Fin 3) K,
      b * a = ∑ j : Fin 21,
        (Matrix.trace (left j * a) * Matrix.trace (right j * b)) • out j

set_option pp.all true in
#print StandardRankClaim
