import R21.CCommon

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {T : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def SimpleTriple (T : Submodule K (Mat K)) : Prop :=
  ∃ A : Fin 3 → Mat K, (∀ i, A i ∈ T) ∧ (∀ i, (A i).rank ≤ 1) ∧ IsUnit (∑ i, A i)

theorem atom_normalize (hn : NoChain T) (A : Mat K) (ha : A ∈ T) (hne : A ≠ 0) (hr : A.rank ≤ 1) :
    ∃ (c : K) (x : Fin 3 → K), x ≠ 0 ∧ x ∈ A.mulVecLin.range ∧
      (c • A) *ᵥ x = x ∧ (c • A).rank ≤ 1 ∧ ∀ v, (c • A) *ᵥ v ∈ K ∙ x := by
  have h0 : A.mulVecLin.range ≠ ⊥ := by
    intro he
    have hz := LinearMap.range_eq_bot.mp he
    apply hne
    ext i j
    have hh := congrArg (fun u : (Fin 3 → K) →ₗ[K] (Fin 3 → K) => u (Pi.single j 1) i) hz
    simpa [Matrix.mulVecLin_apply] using hh
  obtain ⟨x,hx,hx0⟩ := A.mulVecLin.range.ne_bot_iff.mp h0
  have hax : A *ᵥ x ≠ 0 := by
    intro he
    obtain ⟨y,rfl⟩ := hx
    exact hx0 (hn A ha y he)
  have hle : A.mulVecLin.range ≤ K ∙ x := by
    obtain ⟨y,hy⟩ := hx
    change A *ᵥ y = x at hy
    exact rank_one_hits A hr _ y (by rw [hy]; exact Submodule.mem_span_singleton_self x) (by rwa [hy])
  obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp (hle (show A *ᵥ x ∈ A.mulVecLin.range from ⟨x,rfl⟩))
  have hna : a ≠ 0 := by intro h; rw [h,zero_smul] at he; exact hax he.symm
  have hsm (v) : (a⁻¹ • A) *ᵥ v ∈ K ∙ x := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (hle ⟨v,rfl⟩)
  refine ⟨a⁻¹,x,hx0,hx,?_,?_,hsm⟩
  · rw [Matrix.smul_mulVec,← he,inv_smul_smul₀ hna]
  · have he' : (a⁻¹ • A).mulVecLin.range ≤ K ∙ x := by rintro _ ⟨v,rfl⟩; exact hsm v
    have := Submodule.finrank_mono he'
    rwa [Matrix.finrank_range_mulVecLin,finrank_span_singleton hx0] at this

theorem triple_of_preserved [IsAlgClosed K] (hd : finrank K T = 3) (hn : NoChain T)
    (hi : (1 : Mat K) ∈ T) (A : Mat K) (ha : A ∈ T) (hne : A ≠ 0) (hr : A.rank ≤ 1)
    (hp : Preserved T A.mulVecLin.range) : SimpleTriple T := by
  obtain ⟨a,x,hx,hxa,he,hra,hline⟩ := atom_normalize hn A ha hne hr
  have hd1 : finrank K A.mulVecLin.range = 1 := by
    have h0 : finrank K A.mulVecLin.range ≠ 0 := fun h =>
      hx (by have hm := hxa; rw [Submodule.finrank_eq_zero.mp h] at hm; exact hm)
    rw [Matrix.finrank_range_mulVecLin] at h0 ⊢
    omega
  obtain ⟨B,hb,hb0,hbx,hbr⟩ := rank_one_in_kernel hd hn x hx (hp.line hd1 x hxa hx)
  obtain ⟨b,y,hy,_,hyb,hrb,_⟩ := atom_normalize hn B hb hb0 hbr
  let C := (1 : Mat K) - a • A - b • B
  have hC : C ∈ T := T.sub_mem (T.sub_mem hi (T.smul_mem a ha)) (T.smul_mem b hb)
  have hz : (b • B) *ᵥ x = 0 := by rw [Matrix.smul_mulVec,hbx,smul_zero]
  have hcx : C *ᵥ x = 0 := by
    rw [show C = (1 : Mat K) - a • A - b • B from rfl,Matrix.sub_mulVec,
      Matrix.sub_mulVec,Matrix.one_mulVec,he,hz,sub_self,sub_zero]
  have hcy : C *ᵥ y = 0 := by
    apply hn C hC y
    have hm : C *ᵥ y ∈ K ∙ x := by
      unfold C
      rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,hyb,sub_right_comm,sub_self,zero_sub]
      exact Submodule.neg_mem _ (hline y)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    rw [← hc,Matrix.mulVec_smul,hcx,smul_zero]
  have hout : y ∉ K ∙ x := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    apply hy
    calc
      y = (b • B) *ᵥ y := hyb.symm
      _ = 0 := by rw [← hc,Matrix.mulVec_smul,hz,smul_zero]
  have hrc := rank_of_two_nulls C x y hx hout hcx hcy
  refine ⟨![a • A,b • B,C],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact T.smul_mem a ha
    · exact T.smul_mem b hb
    · exact hC
  · intro i; fin_cases i <;> assumption
  · have hh : (∑ i : Fin 3, (![a • A,b • B,C] : Fin 3 → Mat K) i) = 1 := by
      simp [Fin.sum_univ_succ,C]
    rw [hh]
    exact isUnit_one

theorem SimpleTriple.of_dual (h : SimpleTriple (transposeSpace T)) : SimpleTriple T := by
  obtain ⟨A,ha,hr,hu⟩ := h
  refine ⟨fun i => (A i)ᵀ,fun i => ha i,?_,?_⟩
  · intro i
    rw [Matrix.rank_transpose]
    exact hr i
  · rw [← Matrix.transpose_sum]
    exact trans_unit hu.unit

theorem SliceCover.unital_triple [IsAlgClosed K] (h : SliceCover U V W T J) (hc : J.card ≤ 11)
    (hs : FullSides T) (ht : finrank K T = 3) (hi : (1 : Mat K) ∈ T) : SimpleTriple T := by
  obtain ⟨A,ha,hne,hr⟩ := h.has_atom hc hs ht hi
  rcases h.preserves hc hi A ha with hp | hp
  · have hd := hp.dual
    rw [← dual_range] at hd
    have hi' : (1 : Mat K) ∈ transposeSpace T := by
      change (1 : Mat K)ᵀ ∈ T
      rwa [Matrix.transpose_one]
    have ha' : Aᵀ ∈ transposeSpace T := by change (Aᵀ)ᵀ ∈ T; rwa [Matrix.transpose_transpose]
    exact SimpleTriple.of_dual (triple_of_preserved ((trans_dim T).trans ht)
      (h.dual.noChain hc hs.dual hi') hi' Aᵀ ha' (by simpa using hne)
      (by rwa [Matrix.rank_transpose]) hd)
  · exact triple_of_preserved ht (h.noChain hc hs hi) hi A ha hne hr hp

theorem SliceCover.triple [IsAlgClosed K] (h : SliceCover U V W T J) (hc : J.card ≤ 11)
    (hs : FullSides T) (ht : finrank K T = 3) : SimpleTriple T := by
  have hw : ∃ X ∈ T, 3 ≤ X.rank := by
    by_contra! he
    have := h.singular_lower hs (fun X hx => by have := he X hx; omega)
    omega
  obtain ⟨X,hx,hr⟩ := hw
  have hi : IsUnit X := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    have hh := X.rank_le_card_height
    rw [Fintype.card_fin] at hh ⊢
    omega
  let P := hi.unit
  have h1 : (1 : Mat K) ∈ pullSpace T P 1 := by
    change (P : Mat K) * 1 * (1 : Mat K) ∈ T
    rw [mul_one,mul_one]
    exact hx
  obtain ⟨A,ha,hra,hu⟩ := (h.pull P 1).unital_triple hc (hs.pull P 1) ((pull_dim T P 1).trans ht) h1
  refine ⟨fun i => (P : Mat K) * A i,?_,fun i => (Matrix.rank_mul_le_right _ _).trans (hra i),?_⟩
  · intro i
    have h0 : (P : Mat K) * A i * (1 : Mat K) ∈ T := ha i
    rwa [mul_one] at h0
  · rw [← Matrix.mul_sum]
    exact P.isUnit.mul hu

end R21
