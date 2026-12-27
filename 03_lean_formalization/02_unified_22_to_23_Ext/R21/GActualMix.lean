import R21.GActualRank
import R21.GRegularAxes
import R21.GAxisReads
import R21.GRecipAxes2
import R21.GMixExists2
import R21.GAxisZero
import R21.GMixSupport
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21

theorem connected_seven_mixed_support {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore)
    (hs : alg.ConnectedSeven21 core) :
    ∃ (F : Submodule K (Fin 3 → K)) (G : Set I)
      (x y r s u v f g : Fin 3 → K) (l : G → K),
      let a := fun i : G => alg.toCoefficients.gamma (vecMulVec x r) i.val
      let b := fun i : G => alg.toCoefficients.gamma (vecMulVec y s) i.val
      let p := fun i : G => u ᵥ* alg.U i.val
      let q := fun i : G => v ᵥ* alg.U i.val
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
      (∀ i, a i = 0 → p i = 0) ∧ (∀ i, b i = 0 → q i = 0) := by
  obtain ⟨F,G,w,hF,h7,hG,hvis,hT,_,hw,_,him,hsec,hst,hmin,hcol,hr,_,_,l,_,hlz,hrel⟩ :=
    connected_seven_actual_rank alg hl core hs
  obtain ⟨x,y,u,v,r,s,z,t,_,_,_,hxy,hFxy,hux,huy,hvx,hvy,hrs,hL,
    hrz,hrt,hsz,hst',_,_,_,_,hA,hB,hspan⟩ :=
    alg.seven_regular_axes F hF G (by rw [hvis,h7]; decide) hT hcol
      (by intro i hi; rw [hG] at hi; exact hi) hr
  have hn (x r u z : Fin 3 → K) (hux : u ⬝ᵥ x = 1) (hrz : r ⬝ᵥ z = 1) :
      vecMulVec x r ≠ 0 := by
    intro h
    have h0 : u ᵥ* vecMulVec x r = 0 := by rw [h,vecMul_zero]
    rw [vecMul_vecMulVec,hux,one_smul] at h0
    rw [h0,zero_dotProduct] at hrz
    exact zero_ne_one hrz
  obtain ⟨⟨j,hj,haj,hbj⟩,hvis'⟩ :=
    mixed_read_exists_of_minimal_section alg _ G _ _ hA hB
      (hn x r u z hux hrz) (hn y s v t hvy hst') hspan
      (by intro i hi; rw [← hspan]; change i ∈ alg.visibleTestLabels G; rwa [hvis])
      hsec hst hmin
  obtain ⟨η,C,_,_,hC,hrec,hread⟩ := reciprocal_range_of_section alg core G w hw him
  obtain ⟨⟨k,hk,hkC⟩,⟨m,hm,hmC⟩⟩ := GRecipAxes.reciprocalAxes C hrec x y r s u v z t
    (hC.trans hspan) hux huy hvx hvy hrz hrt hsz hst'
  obtain ⟨f,hp⟩ := supported_axis_zero_row_factors_through_relation alg G y s u hB huy l hrel
  obtain ⟨g,hq⟩ := supported_axis_zero_row_factors_through_relation alg G x r v hA hvx l hrel
  refine ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hFxy,hux,huy,hvx,hvy,hrs,hL,hspan,hlz,hrel,
    fun i => hvis' i.val i.property, ⟨⟨j,hj⟩,haj,hbj⟩,hp,hq,?_⟩
  apply mix_support _ _ l _ _ f g (fun i => hvis' i.val i.property) hp hq ⟨⟨j,hj⟩,haj,hbj⟩
  intro i hai hbi
  exact ⟨axis_read_nonzero_row alg η u w _ k hk i.val hai (by rw [← hkC]; exact hread u i.val),
    axis_read_nonzero_row alg η v w _ m hm i.val hbi (by rw [← hmC]; exact hread v i.val)⟩

#print axioms connected_seven_mixed_support
end D4R21
