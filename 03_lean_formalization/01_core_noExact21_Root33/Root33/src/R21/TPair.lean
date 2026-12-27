import R21.TLift
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]
abbrev PairV (K : Type*) := ProfileCol K × ProfileCol K

noncomputable def constraints (E : Submodule K (Mat K)) (u v : ProfileCol K) :
    E →ₗ[K] Module.Dual K (PairV K) where
  toFun C := {
    toFun := fun p => (v ᵥ* C.val) ⬝ᵥ p.1 - (u ᵥ* C.val) ⬝ᵥ p.2
    map_add' := by intros; simp [dotProduct_add];ring
    map_smul' := by intros; simp [dotProduct_smul];ring }
  map_add' := by intros; apply LinearMap.ext; intro p; simp [vecMul_add,add_dotProduct,LinearMap.add_apply];ring
  map_smul' := by intros; apply LinearMap.ext; intro p; simp [vecMul_smul,smul_dotProduct,LinearMap.smul_apply];ring

noncomputable def admissible (E : Submodule K (Mat K)) (u v : ProfileCol K) :
    Submodule K (PairV K) := (constraints E u v).range.dualCoannihilator

theorem admissible_iff (E : Submodule K (Mat K)) (u v : ProfileCol K) (p : PairV K) :
    p ∈ admissible E u v ↔ ∀ C ∈ E,
      (v ᵥ* C) ⬝ᵥ p.1 = (u ᵥ* C) ⬝ᵥ p.2 := by
  rw [admissible,Submodule.mem_dualCoannihilator]
  refine ⟨fun h C hc => sub_eq_zero.mp (h _ ⟨⟨C,hc⟩,rfl⟩),?_⟩
  rintro h _ ⟨C,rfl⟩
  exact sub_eq_zero.mpr (h C.val C.property)

theorem admissible_dim (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (J : (Mat K)ˣ) (hs : ∀ C ∈ E, (C * J.val)ᵀ = C * J.val)
    (y u v : ProfileCol K) (hy : y ≠ 0) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (hi : LinearIndependent K ![u,v]) : finrank K (admissible E u v) ≤ 3 := by
  let f := constraints E u v
  have hz (C : f.ker) (w : ProfileCol K) :
      (u ᵥ* C.val.val) ⬝ᵥ w = 0 ∧ (v ᵥ* C.val.val) ⬝ᵥ w = 0 := by
    have h : f C.val = 0 := C.property
    have ha : (v ᵥ* C.val.val) ⬝ᵥ (0 : ProfileCol K) - (u ᵥ* C.val.val) ⬝ᵥ w = 0 :=
      DFunLike.congr_fun h (0,w)
    have hb : (v ᵥ* C.val.val) ⬝ᵥ w - (u ᵥ* C.val.val) ⬝ᵥ (0 : ProfileCol K) = 0 :=
      DFunLike.congr_fun h (w,0)
    simp only [dotProduct_zero,zero_sub,neg_eq_zero,sub_zero] at ha hb
    exact ⟨ha,hb⟩
  have hrow (C : f.ker) (w : ProfileCol K) :
      w ᵥ* (C.val.val * J.val) ∈ Submodule.span K {y} := by
    rw [← mulVec_transpose,hs _ C.val.property,← mulVec_mulVec]
    obtain ⟨k,hk⟩ := two_q_annihilators_detect_line y u v
      (C.val.val *ᵥ (J.val *ᵥ w)) hy hu hv hi
      (by rw [dotProduct_comm,Matrix.dotProduct_mulVec];exact (hz C _).1)
      (by rw [dotProduct_comm,Matrix.dotProduct_mulVec];exact (hz C _).2)
    exact Submodule.mem_span_singleton.mpr ⟨k,hk.symm⟩
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
  let g : f.ker →ₗ[K] K := {
    toFun := fun C => (C.val.val * J.val) i i
    map_add' := by intros; simp [Matrix.add_mul]
    map_smul' := by intros; simp [Matrix.smul_mul] }
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro C hc
    have h := symmetric_axis_zero _ (hs _ C.val.property) y i hi (hrow C) hc
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg (fun T : Mat K => T * (↑(J⁻¹) : Mat K)) h
    simpa [Matrix.mul_assoc] using hh
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_self] at hk
  have hr := f.finrank_range_add_finrank_ker
  rw [hd] at hr
  have hl := Subspace.finrank_add_finrank_dualCoannihilator_eq f.range
  have h6 : finrank K (PairV K) = 6 := by simp [PairV,ProfileCol,Module.finrank_prod]
  rw [h6] at hl
  change finrank K f.range.dualCoannihilator ≤ 3
  omega

#print axioms admissible_dim
end R21.Joint
