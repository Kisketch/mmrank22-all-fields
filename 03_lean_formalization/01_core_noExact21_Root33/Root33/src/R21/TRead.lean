import R21.TRotation

set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem pencil_lift (d : Alg21 K) (η : ProfileCol K)
    (hs : finrank K (second d η) = 1) :
    ∃ z : second d η, z ≠ 0 ∧ pencil d η ≤ (bundle d η z).range := by
  have hne : second d η ≠ ⊥ := by intro h;rw [h,finrank_bot] at hs;omega
  obtain ⟨w,hw,h0⟩ := (second d η).ne_bot_iff.mp hne
  let z : second d η := ⟨w,hw⟩
  let f := bundle d η z
  have hz : f η = 0 := by
    ext i j
    exact d.hyperplaneSecondConductorFamily_mem η z (Pi.single j 1) (Pi.single i 1)
  have hle : pencil d η ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v,q⟩,rfl⟩
    have hw' := eq_span_singleton_of_mem_of_finrank_eq_one hs hw h0
    have hm : v.val ∈ second d η := v.property
    rw [hw'] at hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have he : v = c • z := Subtype.ext hc.symm
    change (v : second d η) = c • z at he
    subst v
    refine ⟨c • Pi.single q 1,?_⟩
    rw [map_smul]
    ext i j
    simp [f,bundle,jointSymmetrizerBlocks]
    left
    change (Pi.single q (1 : K)) ⬝ᵥ _ = _
    rw [single_dotProduct,one_mul]
  exact ⟨z,fun eq => h0 (congrArg Subtype.val eq),hle⟩

noncomputable def input (d : Alg21 K) (η : ProfileCol K) :
    ProfileCol K →ₗ[K] (Fin 21 → K) := d.toCoefficients.alpha.comp (vecMulVecBilin K K η)

noncomputable def readB (d : Alg21 K) (η : ProfileCol K)
    (z : second d η) (u : ProfileCol K) : Mat K :=
  (d.secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η u)).val

theorem readB_apply (d : Alg21 K) (η : ProfileCol K) (z : second d η) (u t : ProfileCol K) :
    readB d η z u *ᵥ t = bundle d η z t *ᵥ u := by
  ext i
  have hh (q : Fin 3) :
      (readB d η z u) i q = d.hyperplaneSecondConductorFamily η z u (Pi.single i 1) q := by
    simp only [readB,hyperplaneSecondConductorFamily,LinearMap.coe_mk,AddHom.coe_mk,
      LinearMap.comp_apply,secondConductorLinearFamily_apply,vecMulLinear_apply,single_one_vecMul]
    rfl
  calc
    _ = ∑ q, (jointSymmetrizerBlocks (d.hyperplaneSecondConductorFamily η) (z,q) *ᵥ u) i * t q := by
      simp only [jointSymmetrizerBlocks_mulVec_apply]
      change (∑ q, (readB d η z u) i q * t q) = _
      simp_rw [hh]
    _ = _ := by
      change _ = ∑ j, (t ⬝ᵥ (d.hyperplaneSecondConductorFamily η z (Pi.single j 1) (Pi.single i 1))) * u j
      simp only [mulVec,dotProduct,Finset.sum_mul,jointSymmetrizerBlocks]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro q _
      ring

theorem weighted (d : Alg21 K) (η : ProfileCol K) (z : second d η)
    (u v t : ProfileCol K) :
    (∑ i, ((input d η u * (input d t v * z.val)) i) • d.W i) =
      vecMulVec (bundle d η z t *ᵥ u) v := by
  rw [← readB_apply,← mul_vecMulVec,d.exact_formula]
  have hb : d.toCoefficients.beta (readB d η z u) = input d η u * z.val :=
    d.beta_secondConductorMatrix _ z (hyperplaneInput η u)
  change _ = ∑ i, (input d t v i * d.toCoefficients.beta (readB d η z u) i) • d.W i
  rw [hb,mul_left_comm]
  rfl

theorem sum_zero (d : Alg21 K) (w : Fin 21 → K) :
    w ∈ coordinateOrthogonal d.toCoefficients.gamma.range ↔
      ∑ i, w i • d.W i = 0 := by
  have he (C : Mat K) : d.toCoefficients.gamma C ⬝ᵥ w =
      trace ((∑ i, w i • d.W i)*C) := by
    rw [Finset.sum_mul,trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_comm]
    rfl
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro C
    rw [← he,Matrix.zero_mul,trace_zero]
    exact h _ ⟨C,rfl⟩
  · rintro h _ ⟨C,rfl⟩
    change d.toCoefficients.gamma C ⬝ᵥ w = 0
    rw [he,h,Matrix.zero_mul,trace_zero]

#print axioms pencil_lift
#print axioms readB_apply
#print axioms weighted
#print axioms sum_zero
end R21.Joint
