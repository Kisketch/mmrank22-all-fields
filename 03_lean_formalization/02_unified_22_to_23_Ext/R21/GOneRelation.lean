import R21.GVRank
import R21.GQuadratic
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21

theorem seven_unique_relation {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (h7 : G.ncard = 7)
    (h6 : finrank K (Submodule.span K (alg.V '' G)) = 6) :
    ∃ z : G → K, z ≠ 0 ∧ (∑ i : G, z i • alg.V i.val) = 0 ∧
      ∀ b : G → K, (∑ i : G, b i • alg.V i.val) = 0 ↔ ∃ k : K, k • z = b := by
  let f := Fintype.linearCombination K (fun i : G => alg.V i.val)
  have hk : finrank K f.ker = 1 := seven_relation_dimension alg G h7 h6
  have hne : f.ker ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hk
    omega
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan : f.ker = Submodule.span K {z} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hk hz hz0
  have hs (b : G → K) : (∑ i : G, b i • alg.V i.val) = 0 ↔ b ∈ f.ker := by
    rw [LinearMap.mem_ker]
    simp [f, Fintype.linearCombination_apply]
  refine ⟨z,hz0,(hs z).mpr hz,?_⟩
  intro b
  rw [hs b,hspan,Submodule.mem_span_singleton]

theorem seven_second_space {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G : Set I)
    (h6 : finrank K (Submodule.span K (alg.V '' G)) = 6)
    (h2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2) :
    (Submodule.span K (alg.V '' G)) =
      matricesInto (S := Fin 3) (alg.toCoefficients.supportedTestImage G) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (alg.matricesInto_supportedTestImage_le_span G)
  rw [finrank_matricesInto, Fintype.card_fin, h2, h6]

#print axioms seven_unique_relation
#print axioms seven_second_space
end D4R21