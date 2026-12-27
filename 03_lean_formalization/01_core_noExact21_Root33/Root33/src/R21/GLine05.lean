import R21.GAxisRange05b
import R21.GGroupRead05
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21
variable {K I : Type*} [Field K] [Fintype I]

theorem axis_line_bound05 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (x r s u f : Fin 3 → K)
    (a b l : G → K) (ha : ∀ i : G, a i = alg.toCoefficients.gamma (vecMulVec x r) i.val)
    (hA : vecMulVec x r ∈ alg.toCoefficients.supportedTests G)
    (hu : u ⬝ᵥ x = 1) (hrs : LinearIndependent K ![r,s])
    (hp : ∀ i : G, b i • (u ᵥ* alg.U i.val) = l i • f)
    (hpz : ∀ i : G, a i = 0 → u ᵥ* alg.U i.val = 0)
    (Y : Matrix (Fin 3) (Fin 3) K) :
    let V := fun i : G => alg.V i.val
    let P := {i | a i ≠ 0 ∧ b i = 0}
    let M := {i | a i ≠ 0 ∧ b i ≠ 0}
    let X := ∑ i, (l i * (a i / b i)) • V i
    X ≠ 0 → Y ≠ 0 →
    Submodule.span K (V '' M) = Submodule.span K {X,Y} →
    ((P.ncard = 2 ∧ X ∈ matricesInto (S := Fin 3) (K ∙ r) ∧
      ∀ i ∈ P, V i ∈ matricesInto (S := Fin 3) (K ∙ r)) ∨
     (P.ncard = 3 ∧ X ∈ K ∙ Y ∧ Y ∈ matricesInto (S := Fin 3) (K ∙ s))) →
    ∀ i ∈ G, u ᵥ* alg.U i ≠ 0 →
       alg.V i ∈ matricesInto (S := Fin 3) (K ∙ r) ⊔ K ∙ Y := by
  intro V P M X hX hY hspan hcase
  let R := matricesInto (S := Fin 3) (K ∙ r)
  have hl : (∀ i ∈ P, V i ∈ R ⊔ K ∙ Y) ∧
      Submodule.span K (V '' M) ≤ R ⊔ K ∙ Y := by
    rw [hspan]
    rcases hcase with ⟨_,hx,hp'⟩|⟨h3,hxy,hy⟩
    · exact ⟨fun i hi => Submodule.mem_sup_left (hp' i hi), axis_range_pair r X Y hx⟩
    have hs (v : Fin 3 → K) : vecMulVec v r =
        ∑ i : G, (a i * (v ⬝ᵥ (u ᵥ* alg.U i.val))) • V i := by
      have h := alg.supported_test_projection_formula G _ hA u v
      rw [vecMul_vecMulVec,hu,one_smul] at h
      simp only [ha,V]; exact h
    have h := axis_compress a b l (fun i => u ᵥ* alg.U i.val) f r V hp hs
    refine ⟨axis_range_three V P h3.le r s hrs X Y hX hY hxy hy h,?_⟩
    apply Submodule.span_le.mpr
    exact Set.insert_subset_iff.mpr ⟨Submodule.mem_sup_right hxy,Set.singleton_subset_iff.mpr
      (Submodule.mem_sup_right (Submodule.subset_span (by simp)))⟩
  intro i hi hn
  let j : G := ⟨i,hi⟩
  have haj : a j ≠ 0 := fun h => hn (hpz j h)
  by_cases hb : b j = 0
  · exact hl.1 j ⟨haj,hb⟩
  exact hl.2 (Submodule.subset_span ⟨j,⟨haj,hb⟩,rfl⟩)

#print axioms axis_line_bound05
end D4R21
