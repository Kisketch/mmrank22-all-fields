import R21.TJoint
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem independent_rank_one (J : (Mat K)ˣ) (x y : ProfileCol K)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    LinearIndependent K ![J.val,vecMulVec x y] := by
  rw [linearIndependent_fin2]
  have hr := rank_vecMulVec_le x y
  refine ⟨mt (outerProduct_eq_zero_iff x y).mp (not_or.mpr ⟨hx,hy⟩),?_⟩
  intro a ha
  change a • vecMulVec x y = J.val at ha
  have h := (matrix_isUnit_iff_rank_eq_card J.val).mp J.isUnit
  rw [← ha,Fintype.card_fin] at h
  by_cases h0 : a = 0
  · rw [h0,zero_smul,Matrix.rank_zero] at h;omega
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h0)] at h
  omega

theorem split_blocks (f : ProfileCol K →ₗ[K] Mat K) (η : ProfileCol K)
    (hn : η ≠ 0) (hz : f η = 0) (A B : Mat K)
    (hi : LinearIndependent K ![A,B]) (ha : A ∈ f.range) (hb : B ∈ f.range) :
    ∃ h r : ProfileCol K, η ⬝ᵥ h = 0 ∧ η ⬝ᵥ r = 0 ∧ LinearIndependent K ![h,r] ∧
      ∀ t : ProfileCol K, f t = (h ⬝ᵥ t) • A + (r ⬝ᵥ t) • B := by
  have hk : Submodule.span K {η} ≤ f.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr hz
  have hk' := Submodule.finrank_mono hk
  rw [finrank_span_singleton hn] at hk'
  have h3 : finrank K (ProfileCol K) = 3 := by simp [ProfileCol]
  have ht := f.finrank_range_add_finrank_ker
  rw [h3] at ht
  have hle : Submodule.span K (Set.range ![A,B]) ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> assumption
  have hl := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hl
  have hd : finrank K f.range = 2 := by omega
  have hsp := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hi,Fintype.card_fin,hd])
  rw [show Set.range ![A,B] = {A,B} by ext X;simp [eq_comm,or_comm]] at hsp
  obtain ⟨φ,hφ,hφ'⟩ := w37_exists_dual_separating_pair A B hi
  have his : LinearIndependent K ![B,A] := by
    simpa using hi.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective
  obtain ⟨ψ,hψ,hψ'⟩ := w37_exists_dual_separating_pair B A his
  let h := (dotProductEquiv K (Fin 3)).symm ((φ A)⁻¹ • φ.comp f)
  let r := (dotProductEquiv K (Fin 3)).symm ((ψ B)⁻¹ • ψ.comp f)
  have hh (t) : h ⬝ᵥ t = (φ A)⁻¹ * φ (f t) :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply _) t
  have hr (t) : r ⬝ᵥ t = (ψ B)⁻¹ * ψ (f t) :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply _) t
  refine ⟨h,r,by rw [dotProduct_comm,hh,hz,map_zero,mul_zero],
    by rw [dotProduct_comm,hr,hz,map_zero,mul_zero],?_,?_⟩
  · obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    rw [linearIndependent_fin2]
    constructor
    · intro e
      change r = 0 at e
      have h0 := hr v
      rw [e,zero_dotProduct,hv,inv_mul_cancel₀ hψ] at h0
      exact zero_ne_one h0
    intro c e
    change c • r = h at e
    have h0 := hh u
    rw [← e,smul_dotProduct,hr,hu,hψ',mul_zero,smul_zero,inv_mul_cancel₀ hφ] at h0
    exact zero_ne_one h0
  · intro t
    have hm : f t ∈ f.range := ⟨_,rfl⟩
    rw [← hsp] at hm
    obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hm
    rw [hh,hr,← hab]
    simp [hφ',hψ',mul_left_comm _ a,mul_left_comm _ b,hφ,hψ]

#print axioms independent_rank_one
#print axioms split_blocks
end R21.Joint
