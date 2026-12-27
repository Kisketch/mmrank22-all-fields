import MMRank.NormalizedHyperplane
import MMRank.ConductorTestGeometry

set_option autoImplicit false

open MMRank Matrix Module

namespace MMRank.ExactAlgorithm

variable {K I : Type*} [Field K] [Fintype I]

/-- The physical plane attached to the seven labels is the joint column
space of their supported tests. -/
theorem connectedSeven_supportedTests_columnSpan
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : NormalizedHyperplaneCore alg)
    (F : Submodule K (Fin 3 → K)) (G : Set I) (w : I → K)
    (hF : finrank K F = 2)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hT : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hw : w ∈ conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn h.F))
    (hsupp : {i | w i ≠ 0} = G)
    (hprod : (alg.toCoefficients.alphaOn h.F).map (LinearMap.mulRight K w) =
      coordinateSection K alg.toCoefficients.gamma.range G) :
    matrixColumnSpan (alg.toCoefficients.supportedTests G) = F := by
  classical
  have hcols : matrixColumnSpan (alg.toCoefficients.supportedTests G) ≤ F := by
    apply iSup_le
    intro C
    exact (mem_matricesInto F _).mp (alg.supportedTests_columns F G hG C)
  obtain ⟨η, hη, hplane, _⟩ := h.generic_column
  let d : conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)) :=
    ⟨w, hplane ▸ hw⟩
  have hlo := alg.conductor_rank_le_supportedTests_columnSpan η hη d
  change finrank K ((alg.toCoefficients.alphaOn (coordinateHyperplane η)).map
    (LinearMap.mulRight K w)) ≤
      finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests {i | w i ≠ 0})) at hlo
  rw [← hplane, hprod, hsupp, ← (alg.supportedTestsEquiv G).finrank_eq, hT] at hlo
  have hhi := Submodule.finrank_mono hcols
  apply Submodule.eq_of_le_of_finrank_eq hcols
  rw [hF]
  exact Nat.le_antisymm (hF ▸ hhi) hlo


#print axioms connectedSeven_supportedTests_columnSpan
end MMRank.ExactAlgorithm
