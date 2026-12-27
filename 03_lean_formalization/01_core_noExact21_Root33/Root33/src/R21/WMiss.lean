import R21.WMix
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem Five.kill (h : Five d η) (i : Fin 21) :
    ∃ X ∈ L d η, X ≠ 0 ∧ X.rank ≤ 2 ∧ d.toCoefficients.physicalContraction η i X = 0 := by
  let v := d.U i *ᵥ η
  have hv : v ≠ 0 := by
    obtain ⟨a,ha⟩ := read_exists h.good.1 h.one
    have ht := congrFun ha i
    change d.toCoefficients.alpha (hyperplaneInput η a).val i = 1 at ht
    rw [Coefficients.alpha_hyperplaneInput_apply] at ht
    intro e
    change d.U i *ᵥ η = 0 at e
    rw [e,dotProduct_zero] at ht
    exact zero_ne_one ht
  let f := ((Matrix.mulVecBilin K K).flip v).domRestrict (L d η)
  have hd := f.finrank_range_add_finrank_ker
  rw [h.dimL] at hd
  have hle : finrank K f.range ≤ 3 :=
    (Submodule.finrank_le _).trans (by simp)
  have hn : f.ker ≠ ⊥ := by intro e;rw [e,finrank_bot] at hd;omega
  obtain ⟨X,hX,hXn⟩ := f.ker.ne_bot_iff.mp hn
  change X.val *ᵥ v = 0 at hX
  refine ⟨X.val,X.property,fun e => hXn (Subtype.ext e),?_,?_⟩
  · have he : X.val.rank ≠ Fintype.card (Fin 3) := by
      intro hr
      have hu := Matrix.mulVec_surjective_iff_isUnit.mp
        (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)
      exact hv (Matrix.mulVec_injective_iff_isUnit.mpr hu (hX.trans (mulVec_zero _).symm))
    have hh := X.val.rank_le_card_height
    rw [Fintype.card_fin] at he hh
    omega
  · change d.V i *ᵥ (X.val *ᵥ v) = 0
    rw [hX,mulVec_zero]

theorem apart {v y : Col K} {S : Submodule K (Col K)}
    (hy : y ∉ S) (hv : v ∈ S) (he : v ∈ K ∙ y) : v = 0 := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp he
  by_cases ha : a = 0
  · rw [ha,zero_smul]
  exact False.elim (hy (by simpa [smul_smul,ha] using S.smul_mem a⁻¹ hv))

theorem miss [Infinite K] (d : Full K) (X : Box K) (hX : X.rank ≤ 2)
    (v : Col K) (hv : v ≠ 0) :
    ∃ y : Col K, y ≠ 0 ∧ v ∉ K ∙ y ∧
      ∀ j, d.toCoefficients.physicalContraction y j X ∈ K ∙ y →
        d.toCoefficients.physicalContraction y j X = 0 := by
  let S : Option (Fin 21) → Submodule K (Col K)
    | none => K ∙ v
    | some i => (d.V i * X).mulVecLin.range
  have hd (a) : finrank K (S a) ≤ 2 := by
    cases a with
    | none => change finrank K (K ∙ v) ≤ 2;rw [finrank_span_singleton hv];decide
    | some i =>
      change finrank K (d.V i * X).mulVecLin.range ≤ 2
      rw [Matrix.finrank_range_mulVecLin]
      exact (Matrix.rank_mul_le_right _ _).trans hX
  obtain ⟨p,hp,hh⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : Box K)) S
  obtain ⟨y,hy⟩ := exists_eval_all_ne_zero (fun _ : Unit => p) (fun _ => hp)
  have hout (a) : y ∉ S a := by
    intro ha
    have hm : (⊤ : Submodule K (Col K)) ≤ S a := by
      intro z _
      simpa using hh y (hy ()) a () (by simpa using ha) z
    have hu := hd a
    rw [top_unique hm,finrank_top] at hu
    simp [Col] at hu
  refine ⟨y,fun e => hout none (e ▸ (S none).zero_mem),?_,?_⟩
  · exact fun hm => hv (apart (hout none) (Submodule.mem_span_singleton_self _) hm)
  · intro j he
    apply apart (hout (some j)) _ he
    exact ⟨d.U j *ᵥ y,by rw [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec];rfl⟩

end R21.W
