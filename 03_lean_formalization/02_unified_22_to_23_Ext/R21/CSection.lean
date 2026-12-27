import R21.CDiag

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {R T : Submodule K (Mat K)}

theorem section_no_null (hr : finrank K R = 4) (ht : finrank K T = 3) (hsub : T ≤ R)
    (he : ∀ x : Fin 3 → K, x ≠ 0 → 2 ≤ finrank K (evalOn R x).range)
    (A : Mat K) (ha : ∀ B ∈ T, B * A = 0) : A = 0 := by
  by_contra hn
  have hn' : A.transpose ≠ 0 := by simpa using hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn'
  let f := evalOn R (A.transpose i)
  have hle : T ≤ f.ker.map R.subtype := by
    intro B hB
    refine ⟨⟨B,hsub hB⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change (B * A) j i = 0
    rw [ha B hB]
    rfl
  have hd := Submodule.finrank_mono hle
  rw [R.finrank_map_subtype_eq] at hd
  have hv : 2 ≤ finrank K f.range := he _ hi
  have hdim := f.finrank_range_add_finrank_ker
  omega

theorem AllReads.section_full (h : AllReads R) (hr : finrank K R = 4)
    (ht : finrank K T = 3) (hsub : T ≤ R) : FullSides T := by
  constructor
  · intro A hA
    have he := section_no_null ((trans_dim R).trans hr) ((trans_dim T).trans ht)
      (fun X hx => hsub hx) (fun x hx => (h x hx).2) Aᵀ (by
        intro B hb
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,Matrix.transpose_zero]
          using congrArg Matrix.transpose (hA Bᵀ hb))
    simpa using he
  · exact section_no_null hr ht hsub (fun x hx => (h x hx).1)

theorem SliceCover.section [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) (i : Fin 21) (hi : i ∈ J) :
    ∃ T : Submodule K (Mat K), T ≤ R ∧ finrank K T = 3 ∧ (∀ A ∈ T, trace (U i * A) = 0) ∧
      SliceCover U V W T (J.erase i) ∧ SimpleTriple T := by
  obtain ⟨T,ht,hl,hz,he⟩ := h.cut i
  have h11 : (J.erase i).card ≤ 11 := by rw [Finset.card_erase_of_mem hi,hc]
  have hne : T ≠ R := by
    intro e
    subst T
    have := he.full_four hd (allReads_full hr)
    omega
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ht hne)
  have h3 : finrank K T = 3 := by omega
  exact ⟨T,ht,h3,hz,he,he.triple h11 (hr.section_full hd h3 ht) h3⟩

theorem SliceCover.diagonal_section [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) :
    ∃ P Q : (Mat K)ˣ, diagSpace K ≤ pullSpace R P Q := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  obtain ⟨T,ht,_,_,_,hT⟩ := h.section hc hd hr i hi
  obtain ⟨P,Q,hm⟩ := hT.axes
  refine ⟨P,Q,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨j,rfl⟩
  exact ht (hm j)

end R21
