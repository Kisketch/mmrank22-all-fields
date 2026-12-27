import R21.HRaw
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Data
variable (H : Data d c e ξ i η)

include H in
theorem cross_label_ne {k : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support) :
    i ≠ k := by
  intro h
  have hm := H.b.V_mem (common H.b c e hk he)
  apply H.hxi
  rw [show d.V i = d.V k from congrArg d.V h]
  funext j
  have hv := (mem_matricesInto _ _).mp hm (show d.V k j ∈ (d.V k).vecMulLinear.range from
    ⟨Pi.single j 1,by simp;rfl⟩)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hv
  change d.V k j ⬝ᵥ (H.J.val *ᵥ H.a) = 0
  rw [← hr,smul_dotProduct,H.hbx,smul_zero]

theorem x_fixed (x : ProfileCol K) (hx : x ≠ 0) (hW : d.W i = vecMulVec x c.last) :
    ∃ r : K, r ≠ 0 ∧ H.inputAxis = r • x := by
  obtain ⟨r,hr⟩ := single_outer c H.inputAxis i H.hkill
  have he : H.inputAxis = r • x := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ c.last_ne_zero
    have hh := congrArg (fun M : Mat K => M *ᵥ v) hr
    rwa [hW,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      op_smul_eq_smul,dotProduct_comm c.last,hv,one_smul,one_smul] at hh
  exact ⟨r,fun h => H.x_ne (by rw [he,h,zero_smul]),he⟩

theorem high_read {k j : Fin 21} (hk : k ∈ c.support) (hke : k ∈ e.support)
    (hj : j ∈ e.support) (hne : j ≠ k) : c.last ⬝ᵥ (d.U j *ᵥ η) = 0 := by
  have h0 := e.weighted_product ⟨j,hj⟩ ⟨k,hke⟩
  rw [if_neg (fun h => hne (congrArg Subtype.val h.symm)),zero_smul] at h0
  have hW : d.W k * d.U j = 0 := (smul_eq_zero.mp h0).resolve_left hj
  have hm : d.W k *ᵥ (d.U j *ᵥ η) = 0 := by rw [mulVec_mulVec,hW,zero_mulVec]
  obtain ⟨u,hu,hu'⟩ := next_row c k hk
  rw [hu',vecMulVec_mulVec,op_smul_eq_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_right hu

theorem hs_zero {j : Fin 21} (hs : c.last ⬝ᵥ (d.U j *ᵥ η) = 0) :
    H.h ⬝ᵥ (d.V j *ᵥ H.secondAxis) = 0 := by
  have hh := H.raw_pair.2.2.2 j c.last
  rw [dotProduct_comm H.y,H.hsy,zero_mul,add_zero,hs,zero_mul] at hh
  exact hh

theorem a_active [IsAlgClosed K] {j : Fin 21} (hj : j ∈ e.support) (n : ProfileCol K)
    (hw : d.W j = vecMulVec e.first n) (hny : n ⬝ᵥ (d.U ξ *ᵥ η) ≠ 0) :
    H.a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp H.hY
  have hny' : n ⬝ᵥ H.y ≠ 0 := fun h => hny (by rw [← hk,dotProduct_smul,h,smul_zero])
  have hy0 := H.y_ne
  let D := d.rescale H.u
  have ha0 : H.a ≠ 0 := fun h => H.ha (by rw [h,dotProduct_zero])
  obtain ⟨w,hfree⟩ := free_word D η H.hn H.core H.hf H.ht (H.b.rescale H.u)
  obtain ⟨r,hr⟩ := block_top D η H.hn H.J H.a H.y hy0 H.hax w
  let C := sliceMap D η w H.a
  have he : C = r • square H.J H.y := by
    have hh := congrArg (fun B : Mat K => B * (↑(H.J⁻¹) : Mat K)) hr
    rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.smul_mul,vecMulVec_mul] at hh
    exact hh
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    exact ha0 (hfree H.a ((D.gamma_conductorMatrix _ w (hyperplaneInput η H.a)).symm.trans
      ((congrArg D.toCoefficients.gamma he).trans (map_zero _))))
  have h0 : D.toCoefficients.gamma C j = 0 := by
    unfold C sliceMap
    rw [LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,Coefficients.alpha_hyperplaneInput_apply]
    change (H.a ⬝ᵥ (((↑((H.u j)⁻¹) : K) • d.U j) *ᵥ η)) * w.val j = 0
    rw [smul_mulVec,dotProduct_smul,hz,smul_zero,zero_mul]
  change trace (((H.u j : K) • d.W j) * C) = 0 at h0
  rw [hw,he,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,square,
    mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,smul_dotProduct,
    dotProduct_comm e.first,← dotProduct_mulVec,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h0
  exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero hr0 (mul_ne_zero hny' H.hty)) h0

#print axioms cross_label_ne
#print axioms x_fixed
#print axioms hs_zero
#print axioms a_active
end Data
end R21.Solo
