import R21.GAxisPattern
import R21.GCompressedSpace2
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21

def SevenCompression {K I : Type*} [Field K] [Fintype I]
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
      let V := fun i : G => alg.V i.val
      let X := ∑ i, (l i * (a i / b i)) • V i
      let Y := ∑ i, (l i * (b i / a i)) • V i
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
       (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3)) ∧
      X ≠ 0 ∧ Y ≠ 0 ∧ Submodule.span K (V '' M) = Submodule.span K {X,Y} ∧
      (M.ncard = 2 → Submodule.span K (V '' M) = Submodule.span K {X} ∧
        Submodule.span K (V '' M) = Submodule.span K {Y}) ∧
      (P.ncard = 2 → X ∈ matricesInto (S := Fin 3) (Submodule.span K {r}) ∧
        ∀ i ∈ P, V i ∈ matricesInto (S := Fin 3) (Submodule.span K {r})) ∧
      (Q.ncard = 2 → Y ∈ matricesInto (S := Fin 3) (Submodule.span K {s}) ∧
        ∀ i ∈ Q, V i ∈ matricesInto (S := Fin 3) (Submodule.span K {s})) ∧
      (M.ncard = 3 → LinearIndependent K ![X,Y] ∧
        ∀ c d : K, ¬ ∀ i, l i ≠ 0 → a i / b i = c ∨ a i / b i = d)

theorem compression_of_pattern {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hs : SevenAxisPattern alg) : SevenCompression alg := by
  obtain ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz,hcard⟩ := hs
  let a := fun i : G => alg.toCoefficients.gamma (vecMulVec x r) i.val
  let b := fun i : G => alg.toCoefficients.gamma (vecMulVec y s) i.val
  let P := {i | a i ≠ 0 ∧ b i = 0}
  let Q := {i | b i ≠ 0 ∧ a i = 0}
  let M := {i | a i ≠ 0 ∧ b i ≠ 0}
  let V := fun i : G => alg.V i.val
  let X := ∑ i, (l i * (a i / b i)) • V i
  let Y := ∑ i, (l i * (b i / a i)) • V i
  have hA : vecMulVec x r ∈ alg.toCoefficients.supportedTests G := by
    rw [hT]; exact Submodule.subset_span (by simp)
  have hB : vecMulVec y s ∈ alg.toCoefficients.supportedTests G := by
    rw [hT]; exact Submodule.subset_span (by simp)
  have hP := actual_compressed_row alg G x r u f b l hA hux (hrs.ne_zero 0) hp
  have hQ := actual_compressed_row alg G y s v g a l hB hvy (hrs.ne_zero 1) hq
  change (M.ncard = 3 ∧ P.ncard = 2 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 3 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3) at hcard
  have hn : X ≠ 0 ∨ Y ≠ 0 := by
    rcases hcard with h|h|h
    · exact Or.inl (hP h.2.1).1
    · exact Or.inr (hQ h.2.2).1
    · exact Or.inl (hP h.2.1).1
  have hind (h3 : M.ncard = 3) : LinearIndependent K ![X,Y] := by
    obtain ⟨hx,hX,_⟩ := hP (by change P.ncard = 2; omega)
    obtain ⟨hy,hY,_⟩ := hQ (by change Q.ncard = 2; omega)
    exact fixed_rows_independent r s hrs X Y hx hy hX hY
  have hc : M.ncard = 2 ∨ (M.ncard = 3 ∧ LinearIndependent K ![X,Y]) := by
    by_cases h : M.ncard = 3
    · exact Or.inr ⟨h,hind h⟩
    exact Or.inl (by omega)
  obtain ⟨hx,hy,hspan,h2⟩ := mixed_space_of_axes V a b l M hsupp hm hz hrel hn hc
  exact ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz,hcard,hx,hy,hspan,h2,fun h => (hP h).2,
    fun h => (hQ h).2,fun h => ⟨hind h,
      mixed_ratios_not_two a b l V hz (fun i => (hsupp i).mp) (hind h)⟩⟩

#print axioms compression_of_pattern
end D4R21