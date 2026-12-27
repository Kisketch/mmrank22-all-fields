import R21.GroupSlots

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm D4R21
open scoped Classical
namespace R21.Outside

theorem band_kill {K : Type*} [Field K] (r z : Vec K) (hr : r ⬝ᵥ z = 0)
    (M : Mat K) (hm : M ∈ matricesInto (S := Fin 3) (K ∙ r)) : M *ᵥ z = 0 := by
  obtain ⟨y,rfl⟩ := row_outer hm
  rw [outer_at,hr,zero_smul]

theorem exclude_indexed {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (G : Set (Fin 21)) (hG : G.ncard = 7)
    (x y r s : Vec K) (he : LinearIndependent K ![x,y]) (hs : LinearIndependent K ![r,s])
    (p q : G → Vec K)
    (hu : ∀ i : G, U i = vecMulVec x (p i) + vecMulVec y (q i))
    (hv : ∀ z : Vec K, r ⬝ᵥ z = 0 → s ⬝ᵥ z = 0 → ∀ i : G, V i *ᵥ z = 0)
    (ht : ∀ i ∉ G, Matrix.trace (W i * vecMulVec x r) = 0 ∧
      Matrix.trace (W i * vecMulVec y s) = 0)
    (hshape : Shape U V W G.toFinsetᶜ ![x,y] ![r,s]) : False := by
  obtain ⟨a,ha,hx,hy⟩ := common_zero (evalRow x) (evalRow y)
  obtain ⟨b,hb,hr,hs'⟩ := common_zero (evalRow r) (evalRow s)
  change x ⬝ᵥ a = 0 at hx
  change y ⬝ᵥ a = 0 at hy
  rw [dotProduct_comm] at hx hy
  have hJ (i : Fin 21) : i ∉ G.toFinsetᶜ ↔ i ∈ G := by simp
  refine exclude_shape U V W h G.toFinsetᶜ ?_ a b ha hb ?_ ?_ _ _ he hs ?_ ?_ ?_ hshape
  · rw [compl_compl,Set.toFinset_card,Set.fintypeCard_eq_ncard]; exact hG
  · intro i hi
    have hh : U i = _ := hu ⟨i,(hJ i).mp hi⟩
    rw [hh,Matrix.vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,hx,hy,zero_smul,zero_smul,zero_add]
  · intro i hi
    exact hv b hr hs' ⟨i,(hJ i).mp hi⟩
  · intro j; fin_cases j
    · exact hx
    · exact hy
  · intro j; fin_cases j
    · exact hr
    · exact hs'
  · intro k i
    have hi : i.val ∉ G := Set.mem_toFinset.not.mp (Finset.mem_compl.mp i.property)
    fin_cases k
    · exact (ht i hi).1
    · exact (ht i hi).2

theorem triple_case {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (G : Set (Fin 21)) (hG : G.ncard = 7)
    (x y r s f g : Vec K) (he : LinearIndependent K ![x,y]) (hs : LinearIndependent K ![r,s])
    (hf : f ≠ 0) (hg : g ≠ 0) (p q : G → Vec K)
    (hu : ∀ i : G, U i = vecMulVec x (p i) + vecMulVec y (q i))
    (ht : ∀ i ∉ G, Matrix.trace (W i * vecMulVec x r) = 0 ∧
      Matrix.trace (W i * vecMulVec y s) = 0)
    (a b l : G → K)
    (hcov : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hrel : ∀ w : G → K, (∑ i : G, w i • V i) = 0 ↔ ∃ k : K, k • l = w)
    (hp : ∀ i, b i • p i = l i • f) (hq : ∀ i, a i • q i = l i • g)
    (hpz : ∀ i, a i = 0 → p i = 0) (hqz : ∀ i, b i = 0 → q i = 0)
    (hsupp : ∀ i, l i ≠ 0 ↔ a i ≠ 0 ∧ b i ≠ 0)
    (hcover : ∀ c d : K, ¬ ∀ i, l i ≠ 0 → a i / b i = c ∨ a i / b i = d) :
    let P := {i | a i ≠ 0 ∧ b i = 0}
    let Q := {i | b i ≠ 0 ∧ a i = 0}
    let M := {i | a i ≠ 0 ∧ b i ≠ 0}
    let X := ∑ i : G, (l i * (a i / b i)) • V i
    let Y := ∑ i : G, (l i * (b i / a i)) • V i
    M.ncard = 3 → P.ncard = 2 → Q.ncard = 2 → X ≠ 0 → Y ≠ 0 →
    X ∈ matricesInto (S := Fin 3) (K ∙ r) → Y ∈ matricesInto (S := Fin 3) (K ∙ s) →
    (∀ i ∈ P, V i ∈ matricesInto (S := Fin 3) (K ∙ r)) →
    (∀ i ∈ Q, V i ∈ matricesInto (S := Fin 3) (K ∙ s)) →
    Submodule.span K ((fun i : G => V i) '' M) = Submodule.span K {X,Y} → False := by
  intro P Q M X Y hM hP hQ hX hY hXr hYs hPr hQs hspan
  obtain ⟨u,hu'⟩ := row_outer hXr
  obtain ⟨v,hv'⟩ := row_outer hYs
  have hun : u ≠ 0 := fun hz => hX (by rw [hu',hz]; ext; simp [vecMulVec])
  have hvn : v ≠ 0 := fun hz => hY (by rw [hv',hz]; ext; simp [vecMulVec])
  have hcases (i : G) : i ∈ P ∨ i ∈ Q ∨ i ∈ M := by
    have := hcov i
    simp only [P,Q,M,Set.mem_setOf_eq]
    by_cases ha : a i = 0
    · exact Or.inr (Or.inl ⟨this.resolve_left (not_not.mpr ha),ha⟩)
    by_cases hb : b i = 0
    · exact Or.inl ⟨ha,hb⟩
    exact Or.inr (Or.inr ⟨ha,hb⟩)
  have hv (z : Vec K) (hr : r ⬝ᵥ z = 0) (hs' : s ⬝ᵥ z = 0) (i : G) : V i *ᵥ z = 0 := by
    rcases hcases i with h1 | h2 | h3
    · exact band_kill r z hr _ (hPr i h1)
    · exact band_kill s z hs' _ (hQs i h2)
    · have hm : V i ∈ Submodule.span K {X,Y} := hspan ▸
        (show V i ∈ Submodule.span K ((fun t : G => V t) '' M)
          from Submodule.subset_span ⟨i,h3,rfl⟩)
      obtain ⟨a',b',hab⟩ := Submodule.mem_span_pair.mp hm
      rw [← hab,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
        band_kill r z hr X hXr,band_kill s z hs' Y hYs,smul_zero,smul_zero,zero_add]
  apply exclude_indexed U V W h G hG x y r s he hs p q hu hv ht
  obtain ⟨u₀,v₀,hf0,hu0,h0⟩ := two_slots P hP x r f u (fun i => U i) (fun i => V i) (by
    intro i hi
    obtain ⟨p',hp'⟩ := row_outer (hPr i hi)
    refine ⟨p i,p',?_,hp'⟩
    rw [hu,hqz i hi.2]
    simp [vecMulVec] <;> rfl)
  obtain ⟨u₁,v₁,hg1,hv1,h1⟩ := two_slots Q hQ y s g v (fun i => U i) (fun i => V i) (by
    intro i hi
    obtain ⟨q',hq'⟩ := row_outer (hQs i hi)
    refine ⟨q i,q',?_,hq'⟩
    rw [hu,hpz i hi.2]
    simp [vecMulVec] <;> rfl)
  let A : Fin 2 → Fin 3 → Vec K := ![u₀,u₁]
  let B : Fin 2 → Fin 3 → Vec K := ![v₀,v₁]
  have ma (i : M) : a i ≠ 0 := i.property.1
  have mb (i : M) : b i ≠ 0 := i.property.2
  refine mixed_shape_sub U V W G.toFinsetᶜ G (by simp) M hM ![x,y] ![r,s] A B ?_
    (fun i => a i) (fun i => b i) (fun i => l i) ma mb
    (fun i => (hsupp i).mpr i.property)
    (relation_restrict (fun i : G => V i) M l hsupp hrel) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases hcases i with hp' | hq' | hm'
    · obtain ⟨k,hk⟩ := h0 i hp'; exact ⟨0,k,hk⟩
    · obtain ⟨k,hk⟩ := h1 i hq'; exact ⟨1,k,hk⟩
    · exact (hi hm').elim
  · intro c d
    by_contra! hn
    apply hcover c d
    intro i hi
    by_cases he' : a i / b i = c
    · exact Or.inl he'
    · exact Or.inr (hn ⟨i,(hsupp i).mp hi⟩ he')
  · intro i
    change U i = _ • vecMulVec x (u₀ 2) + _ • vecMulVec y (u₁ 2)
    rw [hu i.val,hf0,hg1,proportional_left f _ (mb i) (hp i),proportional_left g _ (ma i) (hq i),
      smul_right_outer,smul_right_outer]
  · change _ = vecMulVec (v₀ 2) r
    rw [hu0,← hu']
    exact support_restrict (fun i : G => V i) M l hsupp (fun i => a i / b i)
  · change _ = vecMulVec (v₁ 2) s
    rw [hv1,← hv']
    exact support_restrict (fun i : G => V i) M l hsupp (fun i => b i / a i)
  · change _ = Submodule.span K {vecMulVec (v₀ 2) r,vecMulVec (v₁ 2) s}
    rw [hu0,hv1,← hu',← hv',← hspan]
    congr 1
    ext w; constructor
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
  · intro j; fin_cases j
    · change u₀ 2 ≠ 0; rwa [hf0]
    · change u₁ 2 ≠ 0; rwa [hg1]
  · intro j; fin_cases j
    · change v₀ 2 ≠ 0; rwa [hu0]
    · change v₁ 2 ≠ 0; rwa [hv1]

#print axioms triple_case
end R21.Outside
