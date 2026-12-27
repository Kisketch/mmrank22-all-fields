import R21.PointUnique

set_option autoImplicit false
open MMRank Matrix Module MMRank.ExactAlgorithm D4R21
open scoped Classical BigOperators

namespace R21.Pure
variable {K I : Type*} [Field K] [Fintype I]


def LocalSeven (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : NormalizedHyperplaneCore alg) (E : Submodule K (I → K)) : Prop :=
  let M := alg.toCoefficients.alphaOn h.F
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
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


theorem local_connected_seven_actual_rank
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore) {E : Submodule K (I → K)} (hs : LocalSeven alg core E) :
    let M := alg.toCoefficients.alphaOn core.F
    let N := alg.toCoefficients.gamma.range
    let D := conductor N M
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

#print axioms local_connected_seven_actual_rank

theorem local_connected_seven_mixed_support {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore)
    {E : Submodule K (I → K)} (hs : LocalSeven alg core E) :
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
    local_connected_seven_actual_rank alg hl core hs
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

#print axioms local_connected_seven_mixed_support

theorem local_seven_axis_pattern_of_connected {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (core : alg.NormalizedHyperplaneCore)
    {E : Submodule K (I → K)} (hs : LocalSeven alg core E) : SevenAxisPattern alg := by
  obtain ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz⟩ := local_connected_seven_mixed_support alg hl core hs
  exact ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz,actual_axis_count alg
      (fun i => (core.nonzero_terms i).2.1) G h7 x y r s u v f g l hux hvy hrs hT hz
      hcov hm hp hq hsupp⟩

#print axioms local_seven_axis_pattern_of_connected



theorem no_local_seven [IsAlgClosed K] (alg : Alg21 K) (core : alg.NormalizedHyperplaneCore)
    (E : Submodule K (Fin 21 → K)) : ¬ LocalSeven alg core E := by
  intro h
  exact Outside.no_compression alg (compression_of_pattern alg
    (local_seven_axis_pattern_of_connected alg rfl core h))

#print axioms no_local_seven
end R21.Pure
