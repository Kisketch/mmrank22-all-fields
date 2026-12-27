import R21.CPairBudget

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {T : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def NoChain (T : Submodule K (Mat K)) : Prop :=
  ∀ A ∈ T, ∀ x : Fin 3 → K, A *ᵥ (A *ᵥ x) = 0 → A *ᵥ x = 0

theorem SliceCover.noChain (h : SliceCover U V W T J) (hc : J.card ≤ 11)
    (hs : FullSides T) (hi : (1 : Mat K) ∈ T) : NoChain T := by
  intro A ha x hx
  have ht : Aᵀ ∈ transposeSpace T := by
    change (Aᵀ)ᵀ ∈ T
    rwa [Matrix.transpose_transpose]
  have h1 : (1 : Mat K) ∈ transposeSpace T := by
    change (1 : Mat K)ᵀ ∈ T
    rwa [Matrix.transpose_one]
  apply h.dual.no_chain hc hs.dual 1 Aᵀ h1 ht isUnit_one _ x
  · rwa [Matrix.vecMul_transpose]
  · rw [Matrix.vecMul_one,Matrix.vecMul_transpose]

theorem zero_mod [IsAlgClosed K] (S G : Submodule K (Fin 3 → K))
    (hm : finrank K S = finrank K ((Fin 3 → K) ⧸ G)) (hs : 0 < finrank K S)
    (ht : 2 ≤ finrank K T) :
    ∃ A ∈ T, A ≠ 0 ∧ ∃ x ∈ S, x ≠ 0 ∧ A *ᵥ x ∈ G := by
  let : Nontrivial S := Module.nontrivial_of_finrank_pos hs
  let g : T →ₗ[K] (S →ₗ[K] ((Fin 3 → K) ⧸ G)) :=
    { toFun := fun A => G.mkQ.comp (A.val.mulVecLin.domRestrict S)
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro x
        change G.mkQ ((A.val + B.val) *ᵥ x.val) = G.mkQ (A.val *ᵥ x.val) + G.mkQ (B.val *ᵥ x.val)
        rw [Matrix.add_mulVec,map_add]
      map_smul' := by
        intro c A
        apply LinearMap.ext
        intro x
        change G.mkQ ((c • A.val) *ᵥ x.val) = c • G.mkQ (A.val *ᵥ x.val)
        rw [Matrix.smul_mulVec,map_smul] }
  by_contra! h
  have hz (x : S) (A : T) (he : g.flip x A = 0) : x = 0 ∨ A = 0 := by
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    by_contra ha
    apply h A.val A.property (fun hn => ha (Subtype.ext hn)) x.val x.property (fun hn => hx (Subtype.ext hn))
    exact (Submodule.Quotient.mk_eq_zero G).mp he
  have hb := finrank_right_le_one_of_nonsingular_bilinear hm g.flip hz
  omega

theorem rank_of_two_nulls (A : Mat K) (x y : Fin 3 → K) (hx : x ≠ 0)
    (hy : y ∉ K ∙ x) (ha : A *ᵥ x = 0) (hb : A *ᵥ y = 0) : A.rank ≤ 1 := by
  have hle : (K ∙ x) ≤ A.mulVecLin.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr ha
  have hlt := lt_of_le_of_ne hle (by
    intro he
    exact hy (he.symm ▸ (show y ∈ A.mulVecLin.ker from hb)))
  have h := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hx] at h
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  omega

theorem rank_one_in_kernel [IsAlgClosed K] (hd : finrank K T = 3) (hn : NoChain T)
    (x : Fin 3 → K) (hx : x ≠ 0)
    (hi : ∀ A ∈ T, A *ᵥ x ∈ K ∙ x) :
    ∃ A ∈ T, A ≠ 0 ∧ A *ᵥ x = 0 ∧ A.rank ≤ 1 := by
  let f := evalOn T x
  let R := f.ker.map T.subtype
  have hsub : R ≤ T := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have hk (A : Mat K) (ha : A ∈ R) : A *ᵥ x = 0 := by obtain ⟨u,hu,rfl⟩ := ha; exact hu
  have hr : f.range ≤ K ∙ x := by rintro _ ⟨A,rfl⟩; exact hi _ A.property
  have hdim := Submodule.finrank_mono hr
  rw [finrank_span_singleton hx] at hdim
  have he := f.finrank_range_add_finrank_ker
  rw [← T.finrank_map_subtype_eq f.ker] at he
  have h2 : 2 ≤ finrank K R := by unfold R; omega
  obtain ⟨S,hS⟩ := (K ∙ x).exists_isCompl
  have h3 := Submodule.finrank_add_eq_of_isCompl hS
  rw [finrank_span_singleton hx,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h3
  have hm : finrank K S = finrank K ((Fin 3 → K) ⧸ (K ∙ x)) := by
    rw [Submodule.finrank_quotient,finrank_span_singleton hx,
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  obtain ⟨A,ha,ha0,y,hy,hy0,hxy⟩ := zero_mod S _ hm (by omega) h2
  have hax := hk A ha
  have hay : A *ᵥ y = 0 := by
    apply hn A (hsub ha) y
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hxy
    rw [← hc,Matrix.mulVec_smul,hax,smul_zero]
  exact ⟨A,hsub ha,ha0,hax,rank_of_two_nulls A x y hx
    (fun hm => hy0 (Submodule.disjoint_def.mp hS.disjoint _ hm hy)) hax hay⟩

end R21
