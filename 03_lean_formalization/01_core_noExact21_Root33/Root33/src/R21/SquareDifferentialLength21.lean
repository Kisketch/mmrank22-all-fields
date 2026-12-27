import R21.MMRank21Bridge
import R21.SquareDifferentialGenericFull
import R21.SquareDifferentialAlphaOn
set_option autoImplicit false


namespace SquareDifferentialLength21

open MMRank
open scoped BigOperators

variable {K I : Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I]

/-- Actual normalized first words, restricted to the labels where a conductor
    word is nonzero, have a square of dimension six. -/
def SquareFullOnEachSupport (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore) : Prop :=
  ∀ z : I → K,
    z ∈ conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F) →
    z ≠ 0 →
    let M := (alg.toCoefficients.alphaOn h.F).map
      (SquareDifferentialRankBridge.labelRestrict
        (Subtype.val : ↥(SquareDifferentialGenericFull.conductorSupport z) → I))
    Module.finrank K (M * M) = 6


end SquareDifferentialLength21
