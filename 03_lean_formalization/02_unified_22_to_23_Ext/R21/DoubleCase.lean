import R21.TripleCase
set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm D4R21
open scoped Classical
namespace R21.Outside

theorem double_case {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (G : Set (Fin 21)) (hG : G.ncard = 7)
    (x y r s f g : Vec K) (he : LinearIndependent K ![x,y]) (hs : LinearIndependent K ![r,s])
    (p q : G → Vec K)
    (hu : ∀ i : G, U i = vecMulVec x (p i) + vecMulVec y (q i))
    (ht : ∀ i ∉ G, Matrix.trace (W i * vecMulVec x r) = 0 ∧
      Matrix.trace (W i * vecMulVec y s) = 0)
    (a b l : G → K) (hcov : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hp : ∀ i, b i • p i = l i • f) (hq : ∀ i, a i • q i = l i • g)
    (hpz : ∀ i, a i = 0 → p i = 0) (hqz : ∀ i, b i = 0 → q i = 0)
    (X Y : Mat K)
    (hgen : ∀ w : Vec K, vecMulVec w r ∈
      Submodule.span K (insert X ((fun i : G => V i) '' {i | a i ≠ 0 ∧ b i = 0}))) :
    let P := {i | a i ≠ 0 ∧ b i = 0}
    let Q := {i | b i ≠ 0 ∧ a i = 0}
    let M := {i | a i ≠ 0 ∧ b i ≠ 0}
    P.ncard = 3 → Q.ncard = 2 → X ≠ 0 → Y ≠ 0 →
    Y ∈ matricesInto (S := Fin 3) (K ∙ s) →
    (∀ i ∈ Q, V i ∈ matricesInto (S := Fin 3) (K ∙ s)) →
    Submodule.span K ((fun i : G => V i) '' M) = K ∙ X →
    Submodule.span K ((fun i : G => V i) '' M) = K ∙ Y → False := by
  intro P Q M hP hQ hX hY hYs hQs hmX hmY
  obtain ⟨w,hw⟩ := row_outer hYs
  have hxy : X ∈ K ∙ Y := by rw [← hmY,hmX]; exact Submodule.mem_span_singleton_self _
  have hpr := axis_range_three (fun i : G => V i) P hP.le r s hs X Y hX hY hxy hYs hgen
  have hcases (i : G) : i ∈ P ∨ i ∈ Q ∨ i ∈ M := by
    have := hcov i
    by_cases ha : a i = 0
    · exact Or.inr (Or.inl ⟨this.resolve_left (not_not.mpr ha),ha⟩)
    by_cases hb : b i = 0
    · exact Or.inl ⟨ha,hb⟩
    exact Or.inr (Or.inr ⟨ha,hb⟩)
  have hm (i : G) (hi : i ∈ M) : ∃ d : K, d • Y = V i := by
    apply Submodule.mem_span_singleton.mp
    rw [← hmY]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  have hv (z : Vec K) (hr : r ⬝ᵥ z = 0) (hs' : s ⬝ᵥ z = 0) (i : G) : V i *ᵥ z = 0 := by
    have hyz := band_kill s z hs' Y hYs
    rcases hcases i with h1 | h2 | h3
    · obtain ⟨A,hA,B,hB,hab⟩ := Submodule.mem_sup.mp (hpr i h1)
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hB
      rw [← hab,Matrix.add_mulVec,Matrix.smul_mulVec,hyz,smul_zero,add_zero]
      exact band_kill r z hr A hA
    · exact band_kill s z hs' _ (hQs i h2)
    · obtain ⟨d,hd⟩ := hm i h3
      rw [← hd,Matrix.smul_mulVec,hyz,smul_zero]
  apply exclude_indexed U V W h G hG x y r s he hs p q hu hv ht
  obtain ⟨u₀,v₀,c,h0⟩ := three_slots P hP x r Y (fun i => U i) (fun i => V i) (by
    intro i hi
    obtain ⟨A,hA,B,hB,hab⟩ := Submodule.mem_sup.mp (hpr i hi)
    obtain ⟨z,hz⟩ := row_outer hA
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hB
    refine ⟨p i,z,d,?_,?_⟩
    · rw [hu,hqz i hi.2];simp [vecMulVec] <;> rfl
    · rw [← hab,hz])
  obtain ⟨u₁,v₁,hg1,hw1,h1⟩ := two_slots Q hQ y s g w (fun i => U i) (fun i => V i) (by
    intro i hi
    obtain ⟨z,hz⟩ := row_outer (hQs i hi)
    refine ⟨q i,z,?_,hz⟩
    rw [hu,hpz i hi.2];simp [vecMulVec] <;> rfl)
  apply triangular_shape U V W G.toFinsetᶜ ![x,y] ![r,s] ![u₀,u₁] ![v₀,v₁] c f
  intro j hj
  let i : G := ⟨j,by simpa using hj⟩
  rcases hcases i with hP'|hQ'|hM'
  · obtain ⟨k,hk,hk'⟩ := h0 i hP'
    left
    refine ⟨k,hk,?_⟩
    change V i = vecMulVec (v₀ k) r + c k • vecMulVec (v₁ 2) s
    rw [hw1,← hw]; exact hk'
  · exact Or.inr (Or.inl (h1 i hQ'))
  · obtain ⟨d,hd⟩ := hm i hM'
    refine Or.inr (Or.inr ⟨l i / b i,l i / a i,d,?_,?_⟩)
    · change U i = _ • vecMulVec x f + _ • vecMulVec y (u₁ 2)
      rw [hu,hg1,proportional_left f _ hM'.2 (hp i),proportional_left g _ hM'.1 (hq i),
        smul_right_outer,smul_right_outer]
    · change V i = d • vecMulVec (v₁ 2) s
      rw [hw1,← hw];exact hd.symm

#print axioms double_case
end R21.Outside
