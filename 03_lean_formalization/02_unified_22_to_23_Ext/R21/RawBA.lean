import R21.Short
set_option autoImplicit false
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical BigOperators
namespace D4R21

variable {K : Type*} [Field K]

-- The input is the original BA identity.
def rawBAAlgorithm (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B * A = ∑ i, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i) :
    ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21) where
  U := U
  V := V
  W := W
  exact_formula := h


end D4R21
