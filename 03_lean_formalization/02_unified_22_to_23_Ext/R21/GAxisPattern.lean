import R21.GActualMix
import R21.GCountReal

set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21

def SevenAxisPattern {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) : Prop :=
    ∃ (F : Submodule K (Fin 3 → K)) (G : Set I)
      (x y r s u v f g : Fin 3 → K) (l : G → K),
      let a := fun i : G => alg.toCoefficients.gamma (vecMulVec x r) i.val
      let b := fun i : G => alg.toCoefficients.gamma (vecMulVec y s) i.val
      let p := fun i : G => u ᵥ* alg.U i.val
      let q := fun i : G => v ᵥ* alg.U i.val
      let P := {i | a i ≠ 0 ∧ b i = 0}
      let Q := {i | b i ≠ 0 ∧ a i = 0}
      let M := {i | a i ≠ 0 ∧ b i ≠ 0}
      G.ncard = 7 ∧ G = {i | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} ∧
      LinearIndependent K ![x,y] ∧ F = Submodule.span K {x,y} ∧
      u ⬝ᵥ x = 1 ∧ u ⬝ᵥ y = 0 ∧ v ⬝ᵥ x = 0 ∧ v ⬝ᵥ y = 1 ∧
      LinearIndependent K ![r,s] ∧
      alg.toCoefficients.supportedTestImage G = Submodule.span K {r,s} ∧
      alg.toCoefficients.supportedTests G = Submodule.span K {vecMulVec x r, vecMulVec y s} ∧
      (∑ i : G, l i • alg.V i.val) = 0 ∧
      (∀ c : G → K, (∑ i : G, c i • alg.V i.val) = 0 ↔ ∃ k : K, k • l = c) ∧
      (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
      (∃ i, a i ≠ 0 ∧ b i ≠ 0) ∧
      (∀ i, b i • p i = l i • f) ∧ (∀ i, a i • q i = l i • g) ∧
      f ≠ 0 ∧ g ≠ 0 ∧ (∀ i, l i ≠ 0 ↔ a i ≠ 0 ∧ b i ≠ 0) ∧
      (∀ i, a i = 0 → p i = 0) ∧ (∀ i, b i = 0 → q i = 0) ∧
      ((M.ncard = 3 ∧ P.ncard = 2 ∧ Q.ncard = 2) ∨
       (M.ncard = 2 ∧ P.ncard = 3 ∧ Q.ncard = 2) ∨
       (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3))

theorem seven_axis_pattern_of_connected {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore)
    (hs : alg.ConnectedSeven21 core) : SevenAxisPattern alg := by
  obtain ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz⟩ := connected_seven_mixed_support alg hl core hs
  exact ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz,actual_axis_count alg
      (fun i => (core.nonzero_terms i).2.1) G h7 x y r s u v f g l hux hvy hrs hT hz
      hcov hm hp hq hsupp⟩

#print axioms seven_axis_pattern_of_connected

end D4R21
