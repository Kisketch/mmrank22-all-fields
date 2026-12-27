import R21.GDependence
import R21.GVLower
import R21.GVUpper
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace D4R21

/-- The relation space is taken on the seven actual labels. -/
theorem seven_relation_dimension {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (h7 : G.ncard = 7)
    (hs : finrank K (Submodule.span K (alg.V '' G)) = 6) :
    finrank K (Fintype.linearCombination K (fun i : G => alg.V i.val)).ker = 1 := by
  classical
  have hd := (Fintype.linearCombination K (fun i : G => alg.V i.val)).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, ← Set.image_eq_range, hs,
      Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, h7] at hd
  omega

theorem seven_product_rank {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (G : Set I)
    (hF : finrank K F = 2) (h7 : G.ncard = 7)
    (hG : G = {i | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hdim : finrank K (alg.toCoefficients.supportedTests G) = 2)
    (hr : ∀ s : Fin 3 → K, s ≠ 0 →
      ¬ (∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests G))
    (hu : ∀ i ∈ G, alg.U i ≠ 0)
    (hv : ∀ i ∈ G, ∃ C ∈ alg.toCoefficients.supportedTests G,
      alg.toCoefficients.gamma C i ≠ 0)
    (M E : Submodule K (I → K)) (w : I → K)
    (hone : (1 : I → K) ∈ M) (hsupp : {i | w i ≠ 0} = G)
    (himage : M.map (LinearMap.mulRight K w) =
      coordinateSection K alg.toCoefficients.gamma.range G)
    (hsection : coordinateSection K E G = coordinateSection K alg.toCoefficients.gamma.range G)
    (hstable : ∀ v ∈ E, coordinateProjection K G v ∈ E)
    (hmin : ∀ A : Set I, (∀ v ∈ E, coordinateProjection K A v ∈ E) →
       A ⊆ G → A.Nonempty → A = G) :
    finrank K (Submodule.span K (alg.V '' G)) = 6 ∧
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
    finrank K (Fintype.linearCombination K (fun i : G => alg.V i.val)).ker = 1 := by
  have hdep := seven_product_forces_dependence alg hl G h7 hu hv M E w hone hsupp
    himage hsection hstable hmin hdim
  have h6 := le_antisymm (seven_dependence_finrank_le_six alg G h7 hdep)
    (seven_V_span_finrank_ge_six alg F G hF h7 hG hdim hr)
  have hlower := seven_image_finrank_ge_two alg F G hF h7 hG hdim hr
  have hmass := alg.supportedTestImage_mass G
  rw [Fintype.card_fin, h6] at hmass
  exact ⟨h6,by omega,seven_relation_dimension alg G h7 h6⟩

#print axioms seven_relation_dimension
#print axioms seven_product_rank
end D4R21