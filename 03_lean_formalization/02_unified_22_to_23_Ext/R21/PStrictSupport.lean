import R21.PencilRead
set_option autoImplicit false
set_option maxHeartbeats 700000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem rank_one_output_bound {X : Type*} [AddCommGroup X] [Module K X]
    (L : Fin 21 → X →ₗ[K] ProfileCol K) (hli : LinearIndependent K L)
    (I : Set (Fin 21)) (f : X → K)
    (hh : ∀ i ∈ I, ∃ u : ProfileCol K, ∀ x, L i x = f x • u) :
    I.ncard ≤ 3 := by
  choose u hu using fun i : I => hh i.val i.property
  have hli' := hli.comp (fun i : I => i.val) Subtype.val_injective
  have hi : LinearIndependent K u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli' c
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,Function.comp_apply,hu,LinearMap.zero_apply]
    have hzero : f x • (0 : ProfileCol K) = 0 := smul_zero _
    rw [← hzero,← hc,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
  have h := hi.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Set.fintypeCard_eq_ncard] at h

theorem alt_mem (d : Alg21 K) (η : ProfileCol K)
    (J : (Mat K)ˣ) (hs : ∀ C ∈ envelope d η, (C * J.val)ᵀ = C * J.val)
    (z t : ProfileCol K) :
    J.val * (vecMulVec z t - vecMulVec t z) ∈ traceComplement (envelope d η) := by
  apply (mem_traceComplement _ _).mpr
  intro C hC
  rw [trace_mul_comm,← Matrix.mul_assoc,Matrix.mul_sub,trace_sub,
    mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec]
  rw [sub_eq_zero,dotProduct_comm,Matrix.dotProduct_mulVec,← mulVec_transpose,hs C hC]

theorem strict_support (d : Alg21 K) (η : ProfileCol K) (hg : W72Generic d η)
    (J : (Mat K)ˣ) (hs : ∀ C ∈ envelope d η, (C * J.val)ᵀ = C * J.val)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (p s : ProfileCol K) (htest : Test d p s)
    (hv : ∀ i ∈ labels d p s, ∀ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η}) :
    (labels d p s).ncard = 3 := by
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one p htest.1
  let f := fun T : Mat K => ((↑(J⁻¹) : Mat K) *ᵥ (T *ᵥ p)) ⬝ᵥ p
  apply le_antisymm _ htest.2.2.2.1
  apply rank_one_output_bound _ hli _ f
  intro i hi
  obtain ⟨r,hr⟩ := htest.2.2.1 i hi
  change vecMulVec p r = d.U i at hr
  have he : d.U i *ᵥ η = (r ⬝ᵥ η) • p := by
    rw [← hr,vecMulVec_mulVec,op_smul_eq_smul]
  have read (T : Mat K) : d.toCoefficients.physicalContraction η i T =
      (r ⬝ᵥ η) • (d.V i *ᵥ (T *ᵥ p)) := by
    rw [Coefficients.physicalContraction_apply,he,mulVec_smul,mulVec_smul]
  refine ⟨(r ⬝ᵥ η) • (d.V i *ᵥ (J.val *ᵥ t)),?_⟩
  intro T
  rw [read,smul_comm (f T)]
  by_cases h0 : r ⬝ᵥ η = 0
  · rw [h0,zero_smul,zero_smul]
  have hz (z : ProfileCol K) (h : z ⬝ᵥ p = 0) :
      d.V i *ᵥ (J.val *ᵥ z) ∈ Submodule.span K {η} := by
    have hh := hv i hi _ (alt_mem d η J hs z t)
    rw [read,← mulVec_mulVec,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,ht,h,one_smul,zero_smul,sub_zero] at hh
    simpa only [inv_smul_smul₀ h0] using
      (Submodule.span K {η}).smul_mem (r ⬝ᵥ η)⁻¹ hh
  exact congrArg ((r ⬝ᵥ η) • ·) (axis_compress_read d η hg i J p t ht hz (T *ᵥ p))

#print axioms rank_one_output_bound
#print axioms alt_mem
#print axioms strict_support
end R21.Pure
