import R21.GOneRelation
import R21.GColPlane
import R21.WP1C_ConnectedSeven

set_option autoImplicit false

open MMRank Matrix Module
open scoped Classical BigOperators

namespace D4R21

variable {K I : Type*} [Field K] [Fintype I]

theorem connected_seven_actual_rank
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore) (hs : alg.ConnectedSeven21 core) :
    let M := alg.toCoefficients.alphaOn core.F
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
      (∀ A : Set I, (∀ v ∈ E, coordinateProjection K A v ∈ E) →
        A ⊆ G → A.Nonempty → A = G) ∧
      matrixColumnSpan (alg.toCoefficients.supportedTests G) = F ∧
      finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
      finrank K (Submodule.span K (alg.V '' G)) = 6 ∧
      Submodule.span K (alg.V '' G) =
        matricesInto (S := Fin 3) (alg.toCoefficients.supportedTestImage G) ∧
      ∃ z : G → K, z ≠ 0 ∧ (∑ i : G, z i • alg.V i.val) = 0 ∧
        ∀ b : G → K, (∑ i : G, b i • alg.V i.val) = 0 ↔ ∃ k : K, k • z = b := by
  obtain ⟨F,G,w,hF,h7,hG,hv,hT,hr,hw,hsupp,himage,hsection,hstable,hmin⟩ := hs
  have hu : ∀ i ∈ G, alg.U i ≠ 0 := fun i _ => (core.nonzero_terms i).1
  have hvis : ∀ i ∈ G, ∃ C ∈ alg.toCoefficients.supportedTests G,
      alg.toCoefficients.gamma C i ≠ 0 := by
    intro i hi
    change i ∈ alg.visibleTestLabels G
    rwa [hv]
  have hcol := alg.connectedSeven_supportedTests_columnSpan core F G w hF
    (by intro i hi; rw [hG] at hi; exact hi) hT hw hsupp himage
  obtain ⟨h6, h2, _⟩ := seven_product_rank alg hl F G hF h7 hG hT hr hu hvis
    _ _ w core.one_mem hsupp himage hsection hstable hmin
  exact ⟨F,G,w,hF,h7,hG,hv,hT,hr,hw,hsupp,himage,hsection,hstable,hmin,
    hcol,h2,h6,seven_second_space alg G h6 h2,seven_unique_relation alg G h7 h6⟩

#print axioms connected_seven_actual_rank
end D4R21