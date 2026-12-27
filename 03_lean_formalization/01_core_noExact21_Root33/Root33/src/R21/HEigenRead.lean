import R21.HFixedTrans
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem eigen_read (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hc : c.F = coordinateHyperplane η)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ha : a ≠ 0) 
    (ζ : Fin 21 → K) (hpair : PairEq d η J a y h f ζ)
    (A B : Module.End K (PlaneV y))
    (hobs : ∀ z, R21.Joint.OneRead d η J a h f z.val (A z).val (B z).val)
    (v : PlaneV y) (hv0 : v ≠ 0) (r : K) (heig : A v = r • v) : B v ≠ 0 := by
  intro hzero
  let l := r • h + (1 + r * (y ⬝ᵥ a)) • f
  have hl : l ≠ 0 := by
    intro he
    obtain ⟨hr0,h0⟩ := LinearIndependent.pair_iff.mp hpair.2.2.1 _ _ he
    rw [hr0,zero_mul,add_zero] at h0
    exact one_ne_zero h0
  let x := J.val *ᵥ a
  have hx : x ≠ 0 := fun e =>
    ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (e.trans (mulVec_zero _).symm))
  have hm : input d η v.val ∈ d.toCoefficients.alphaOn c.F := by
    rw [hc]
    exact ⟨_,(hyperplaneInput η v.val).property,rfl⟩
  have hm0 : input d η v.val ≠ 0 := by
    intro e
    apply hv0
    apply Subtype.ext
    apply hyperplaneInput_injective η hn
    change hyperplaneInput η v.val = hyperplaneInput η 0
    rw [map_zero]
    exact Subtype.ext (d.alpha_injective (e.trans (map_zero _).symm))
  have hp : input d η v.val * d.toCoefficients.beta (vecMulVec x l) = 0 := by
    funext i
    change d.toCoefficients.alpha (hyperplaneInput η v.val).val i *
      trace (d.V i * vecMulVec x l) = 0
    rw [Coefficients.alpha_hyperplaneInput_apply,mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ l]
    have hz := hobs v i
    rw [hzero,heig] at hz
    simp only [Submodule.coe_zero,Submodule.coe_smul,
      mulVec_zero,dotProduct_zero,add_zero,mulVec_smul,dotProduct_smul,smul_eq_mul] at hz
    have h1 := hpair.2.2.2 i a
    have h2' := hpair.2.2.2 i v.val
    rw [show y ⬝ᵥ v.val = 0 from v.property,zero_mul,add_zero] at h2'
    unfold l x
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    linear_combination hz + (r * (v.val ⬝ᵥ (d.U i *ᵥ η))) * h1 -
      (r * (a ⬝ᵥ (d.U i *ᵥ η))) * h2'
  have hz := (c.full_nz _ hm _ ⟨_,rfl⟩ hp).resolve_left hm0
  have he : vecMulVec x l = 0 := d.beta_injective (hz.trans (map_zero _).symm)
  exact (outerProduct_eq_zero_iff x l).mp he |>.elim hx hl



#print axioms eigen_read
end R21.Solo
