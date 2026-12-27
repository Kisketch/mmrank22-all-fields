import MMRank.NormalizedHyperplane
import MMRank.CoordinateDecomposition
import Cap.W58PlaneCapSevenAndTestExtraction
set_option autoImplicit false
set_option maxRecDepth 20000

open MMRank Matrix Module
open scoped Classical BigOperators

namespace MMRank.ExactAlgorithm

variable {K I : Type*} [Field K] [Fintype I]

def ConnectedSeven21 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : NormalizedHyperplaneCore alg) : Prop :=
  let M := alg.toCoefficients.alphaOn h.F
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
  let E := M * D
  ∃ (F : Submodule K (Fin 3 → K)) (G : Set I) (w : I → K),
    finrank K F = 2 ∧ G.ncard = 7 ∧
    G = {i | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} ∧
    alg.visibleTestLabels G = G ∧
    finrank K (alg.toCoefficients.supportedTests G) = 2 ∧
    (∀ s : Fin 3 → K, s ≠ 0 →
      ¬ (∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G)) ∧
    w ∈ D ∧ {i | w i ≠ 0} = G ∧
    M.map (LinearMap.mulRight K w) = coordinateSection K N G ∧
    coordinateSection K E G = coordinateSection K N G ∧
    (∀ v ∈ E, coordinateProjection K G v ∈ E) ∧
    (∀ A : Set I, (∀ v ∈ E, coordinateProjection K A v ∈ E) → A ⊆ G → A.Nonempty → A = G)


end MMRank.ExactAlgorithm
