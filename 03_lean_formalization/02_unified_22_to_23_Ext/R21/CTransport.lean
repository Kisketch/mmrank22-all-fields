import R21.CSection

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {R : Submodule K (Mat K)}

theorem eval_pull (h : ∀ v : Fin 3 → K, v ≠ 0 → 2 ≤ finrank K (evalOn R v).range)
    (P Q : (Mat K)ˣ) (v : Fin 3 → K) (hv : v ≠ 0) :
    2 ≤ finrank K (evalOn (pullSpace R P Q) v).range := by
  let y := (↑Q⁻¹ : Mat K) *ᵥ v
  have hy := h y (unit_nonzero Q⁻¹ v hv)
  have hs : (evalOn R y).range.map (↑P⁻¹ : Mat K).mulVecLin ≤
      (evalOn (pullSpace R P Q) v).range := by
    rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
    let B := (↑P⁻¹ : Mat K) * A.val * (↑Q⁻¹ : Mat K)
    have hb : B ∈ pullSpace R P Q := by
      change (P : Mat K) * ((↑P⁻¹ : Mat K) * A.val * (↑Q⁻¹ : Mat K)) * (Q : Mat K) ∈ R
      rw [← Matrix.mul_assoc (P : Mat K),← Matrix.mul_assoc (P : Mat K),
        Units.mul_inv,one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
      exact A.property
    refine ⟨⟨B,hb⟩,?_⟩
    change ((↑P⁻¹ : Mat K) * A.val * (↑Q⁻¹ : Mat K)) *ᵥ v =
      (↑P⁻¹ : Mat K) *ᵥ (A.val *ᵥ ((↑Q⁻¹ : Mat K) *ᵥ v))
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact (hy.trans_eq (Submodule.equivMapOfInjective _ (unit_injective P⁻¹) _).finrank_eq).trans
    (Submodule.finrank_mono hs)

theorem AllReads.pull (h : AllReads R) (P Q : (Mat K)ˣ) :
    AllReads (pullSpace R P Q) := by
  intro v hv
  refine ⟨eval_pull (fun x hx => (h x hx).1) P Q v hv,?_⟩
  have e : transposeSpace (pullSpace R P Q) =
      pullSpace (transposeSpace R) (trans_unit Q).unit (trans_unit P).unit := by
    ext A
    change (P : Mat K) * Aᵀ * (Q : Mat K) ∈ R ↔ ((Q : Mat K)ᵀ * A * (P : Mat K)ᵀ)ᵀ ∈ R
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [e]
  exact eval_pull (fun x hx => (h x hx).2) _ _ v hv

theorem diag_extend (hd : finrank K R = 4) (hg : diagSpace K ≤ R)
    (A : Mat K) (ha : A ∈ R) (hn : A ∉ diagSpace K) :
    ∀ M ∈ R, ∃ c : K, M - c • A ∈ diagSpace K := by
  let S := diagSpace K ⊔ K ∙ A
  have hsub : S ≤ R := sup_le hg ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
  have hlt : diagSpace K < S := lt_of_le_of_ne le_sup_left (by
    intro he
    have hle : (K ∙ A) ≤ S := le_sup_right
    exact hn (he.symm ▸ hle (Submodule.mem_span_singleton_self A)))
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  rw [diag_dim] at hl
  have hh := Submodule.finrank_mono hsub
  have he := Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  intro M hm
  have hm' : M ∈ S := he.symm ▸ hm
  obtain ⟨X,hx,Y,hy,hxy⟩ := Submodule.mem_sup.mp hm'
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨c,by rw [hc,← hxy,add_sub_cancel_right];exact hx⟩

theorem off_column (hd : finrank K R = 4) (hg : diagSpace K ≤ R)
    (h : AllReads R) (A : Mat K) (ha : A ∈ R) (hn : A ∉ diagSpace K) (j : Fin 3) :
    ∃ i, i ≠ j ∧ A i j ≠ 0 := by
  by_contra! hz
  let v : Fin 3 → K := Pi.single j 1
  have hv : v ≠ 0 := by simp [v]
  have hm : (evalOn R v).range ≤ K ∙ v := by
    rintro _ ⟨X,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨X.val j j,?_⟩
    obtain ⟨c,hc⟩ := diag_extend hd hg A ha hn X.val X.property
    funext i
    change X.val j j * v i = (X.val *ᵥ v) i
    by_cases hi : i = j
    · subst i; simp [v]
    · have he := (diag_mem _).mp hc i j hi
      simp [hz i hi] at he
      simp [v,he,hi]
  have h1 := Submodule.finrank_mono hm
  rw [finrank_span_singleton hv] at h1
  have := (h v hv).1
  omega

end R21
