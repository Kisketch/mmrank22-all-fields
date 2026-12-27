import R21.GAxisCompress2
import R21.GAxisThree
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21

theorem actual_compressed_row {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (x r u f : Fin 3 → K) (b l : G → K)
    (hA : vecMulVec x r ∈ alg.toCoefficients.supportedTests G)
    (hu : u ⬝ᵥ x = 1) (hr : r ≠ 0)
    (hp : ∀ i, b i • (u ᵥ* alg.U i.val) = l i • f) :
    let a := fun i : G => alg.toCoefficients.gamma (vecMulVec x r) i.val
    let P := {i | a i ≠ 0 ∧ b i = 0}
    let X := ∑ i : G, (l i * (a i / b i)) • alg.V i.val
    P.ncard = 2 →
      X ≠ 0 ∧ X ∈ matricesInto (S := Fin 3) (Submodule.span K {r}) ∧
      ∀ i ∈ P, alg.V i.val ∈ matricesInto (S := Fin 3) (Submodule.span K {r}) := by
  intro a P X hP
  let V := fun i : G => alg.V i.val
  have hs (y : Fin 3 → K) : vecMulVec y r =
      ∑ i : G, (a i * (y ⬝ᵥ (u ᵥ* alg.U i.val))) • V i := by
    have h := alg.supported_test_projection_formula G _ hA u y
    rw [vecMul_vecMulVec,hu,one_smul] at h
    exact h
  have h := axis_compress a b l (fun i => u ᵥ* alg.U i.val) f r V hp hs
  obtain ⟨he,hX,hV⟩ := axis_three_line V P (Set.toFinite P) hP X r hr h
  refine ⟨hX,?_,hV⟩
  rw [← he]
  exact Submodule.subset_span (Set.mem_insert X _)

#print axioms actual_compressed_row
end D4R21
