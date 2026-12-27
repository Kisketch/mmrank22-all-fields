import R21.RJoin
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem aligned_bound (d : Alg21 K) (η : ProfileCol K) (hg : W72Generic d η)
    (J : (Mat K)ˣ) (hs : ∀ C ∈ envelope d η, (C * J.val)ᵀ = C * J.val)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (p : ProfileCol K) (hp : p ≠ 0)
    (hv : ∀ i ∈ {i | d.U i *ᵥ η ∈ Submodule.span K {p}}, ∀ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η}) :
    ({i | d.U i *ᵥ η ∈ Submodule.span K {p}}).ncard ≤ 3 := by
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one p hp
  let f := fun T : Mat K => ((↑(J⁻¹) : Mat K) *ᵥ (T *ᵥ p)) ⬝ᵥ p
  apply rank_one_output_bound _ hli _ f
  intro i hi
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hi
  have he : d.U i *ᵥ η = k • p := hk.symm
  have read (T : Mat K) : d.toCoefficients.physicalContraction η i T =
      k • (d.V i *ᵥ (T *ᵥ p)) := by
    rw [Coefficients.physicalContraction_apply,he,mulVec_smul,mulVec_smul]
  refine ⟨k • (d.V i *ᵥ (J.val *ᵥ t)),?_⟩
  intro T
  rw [read,smul_comm (f T)]
  by_cases h0 : k = 0
  · rw [h0,zero_smul,zero_smul]
  have hz (z : ProfileCol K) (h : z ⬝ᵥ p = 0) :
      d.V i *ᵥ (J.val *ᵥ z) ∈ Submodule.span K {η} := by
    have hh := hv i hi _ (alt_mem d η J hs z t)
    rw [read,← mulVec_mulVec,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,ht,h,one_smul,zero_smul,sub_zero] at hh
    simpa only [inv_smul_smul₀ h0] using
      (Submodule.span K {η}).smul_mem k⁻¹ hh
  exact congrArg (k • ·) (axis_compress_read d η hg i J p t ht hz (T *ᵥ p))


theorem axis_atom (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : W72Generic d η) (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (he : (profile d η).2.1 = 4)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (b : PhysicalAtom d)
    (hb : ∀ i ∈ b.support, a ⬝ᵥ (d.U i *ᵥ η) = 0) :
    a ⬝ᵥ b.first = 0 ∧ b.last ⬝ᵥ (J.val *ᵥ a) = 0 ∧
    b.support = {i | d.U i *ᵥ η ∈ Submodule.span K {b.first}} ∧
    b.support = {i | d.U i ∈ fixedColumnSpace (Q := Fin 3) b.first} := by
  let G := {i | d.U i *ᵥ η ∈ Submodule.span K {b.first}}
  have hcol (i : Fin 21) (hi : d.U i ∈ fixedColumnSpace (Q := Fin 3) b.first) : i ∈ G := by
    obtain ⟨v,hv⟩ := hi
    change vecMulVec b.first v = d.U i at hv
    apply Submodule.mem_span_singleton.mpr
    exact ⟨v ⬝ᵥ η,by rw [← hv,vecMulVec_mulVec,op_smul_eq_smul]⟩
  have hsub : b.support ⊆ G := fun i hi => hcol i (b.U_mem hi)
  have hc : b.support.ncard = 3 := b.card_support
  have h1 := c.one_mem
  rw [hf] at h1
  obtain ⟨m,hm⟩ := d.exists_normalizing_row η hn h1
  have hap : a ⬝ᵥ b.first = 0 := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show b.support.ncard ≠ 0 by omega)
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hsub hi)
    have hk0 : k ≠ 0 := by
      intro hz
      have heq := hm i
      rw [← hk,hz,zero_smul,dotProduct_zero] at heq
      exact zero_ne_one heq
    have hh := hb i hi
    rw [← hk,dotProduct_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hk0
  have hC : b.test ∈ envelope d η := by
    exact le_mul_of_one_mem _ _ h1 (b.test_mem_conductor η hn h1)
  have hlast : b.last ⬝ᵥ (J.val *ᵥ a) = 0 := by
    have hs := (h b.test hC).1
    unfold PhysicalAtom.test at hs
    rw [vecMulVec_mul,transpose_vecMulVec] at hs
    obtain ⟨k,hk⟩ := exists_smul_of_cross_products_zero b.first (b.last ᵥ* J.val)
      b.first_ne_zero (by intro i j; apply sub_eq_zero.mpr
                          simpa only [vecMulVec_apply,mul_comm] using
                            (congrFun (congrFun hs i) j).symm)
    rw [dotProduct_mulVec,hk,smul_dotProduct,dotProduct_comm,hap,smul_zero]
  obtain ⟨x,z,hi,hx,hz⟩ := axis_band d η J a y hy h
  have hli := full_sand d η (tight_band d η hn c hf he a x z ha hi hx hz).1
  have hupper : G.ncard ≤ 3 := by
    apply aligned_bound d η hg J (fun C hC => (h C hC).1) hli b.first b.first_ne_zero
    intro i hi'
    apply vanish_of_band d η hn c hf he a x z ha hi hx hz
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hi'
    rw [← hk,dotProduct_smul,hap,smul_zero]
  have heq : b.support = G := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  refine ⟨hap,hlast,heq,Set.Subset.antisymm (fun i hi => b.U_mem hi) ?_⟩
  intro i hi'
  rw [heq]
  exact hcol i hi'

#print axioms aligned_bound
#print axioms axis_atom
end R21.Joint
