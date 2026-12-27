import R21.ZTwoHidden
import R21.GDTwoEq
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
theorem square_lift (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (z : second d η) (hz : z ≠ 0) (t x y : ProfileCol K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : bundle d η z t = vecMulVec x y)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) :
    finrank K (pairWords d η u v) ≤ 4 →
    ∀ j, d.U j *ᵥ η ∈ K ∙ y → d.W j ∈ fixedColumnSpace (Q := Fin 3) x := by
  let P := pairWords d η u v
  let B := d.toCoefficients.betaInto (coordinateHyperplane η)
  obtain ⟨b,hb⟩ := exists_dotProduct_eq_one _ hy
  rw [dotProduct_comm] at hb
  let m := input d η b
  have hmb : m ∈ d.toCoefficients.alphaOn (coordinateHyperplane η) :=
    ⟨_,(hyperplaneInput η b).property,rfl⟩
  have hzB (r : B) : synthW d (m*r.val) = 0 :=
    (sum_zero d _).mp (d.restricted_product_le_orthogonal _ (Submodule.mul_mem_mul hmb r.property))
  let f := ((synthW d).comp ((LinearMap.mulLeft K m).comp (LinearMap.mulLeft K m))).domRestrict P
  have hr : fixedColumnSpace (Q := Fin 3) x ≤ f.range := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨l,hl⟩ := universal_lift d η hn c hf ht z a t x y hR
    have h1 := hl u
    have h2 := hl v
    have h3 := hl b
    rw [hu,zero_smul,sub_zero] at h1
    rw [hv,zero_smul,sub_zero] at h2
    rw [hb,one_smul] at h3
    refine ⟨⟨l,h1,h2⟩,?_⟩
    have hh : synthW d (m * (m * l - input d t a * z.val)) = 0 := hzB ⟨_,h3⟩
    rw [mul_sub,map_sub,sub_eq_zero] at hh
    change synthW d (m * (m * l)) = vecMulVec x a
    rw [hh]
    have hw := weighted d η z b a t
    rw [hR,vecMulVec_mulVec,op_smul_eq_smul,hb,one_smul] at hw
    exact hw
  have h3 := Submodule.finrank_mono hr
  rw [finrank_fixedColumnSpace hx,Fintype.card_fin] at h3
  have hP : z.val ∈ P :=
    ⟨MMRank.mem_conductor.mp z.property _ ⟨_,(hyperplaneInput η u).property,rfl⟩,
     MMRank.mem_conductor.mp z.property _ ⟨_,(hyperplaneInput η v).property,rfl⟩⟩
  have hk : f.ker ≠ ⊥ := by
    intro he
    have hmz : m*z.val ∈ B := MMRank.mem_conductor.mp z.property m hmb
    have hker : (⟨z.val,hP⟩ : P) ∈ f.ker := hzB ⟨_,hmz⟩
    rw [he,Submodule.mem_bot] at hker
    exact hz (Subtype.ext (congrArg (fun t : P => t.val) hker))
  have h1 := Submodule.one_le_finrank_iff.mpr hk
  have hh := f.finrank_range_add_finrank_ker
  intro hc j hj
  have hm : f.range = fixedColumnSpace (Q := Fin 3) x := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq hr
    rw [finrank_fixedColumnSpace hx,Fintype.card_fin]
    change finrank K P ≤ 4 at hc
    refine le_antisymm h3 ?_
    have hle : finrank K f.range + 1 ≤ 4 := (Nat.add_le_add_left h1 _).trans (hh.le.trans hc)
    exact Nat.le_of_succ_le_succ hle
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hj
  have h1' := c.one_mem
  rw [hf] at h1'
  obtain ⟨g,hg⟩ := d.exists_normalizing_row η hn h1'
  have hq0 : q ≠ 0 := by
    intro hz
    have he := hg j
    rw [← hq,hz,zero_smul,dotProduct_zero] at he
    exact zero_ne_one he
  let l : Fin 21 → K := fun i => if i = j then (q*q)⁻¹ else 0
  have hl (w : ProfileCol K) (hw : y ⬝ᵥ w = 0) : input d η w * l ∈ B := by
    have hz : input d η w * l = 0 := by
      funext i
      change d.toCoefficients.alpha (hyperplaneInput η w).val i * l i = 0
      rw [Coefficients.alpha_hyperplaneInput_apply]
      by_cases he : i = j
      · subst i;rw [← hq,dotProduct_smul,dotProduct_comm w,hw,smul_zero,zero_mul]
      rw [show l i = 0 from if_neg he,mul_zero]
    rw [hz];exact B.zero_mem
  rw [← hm]
  refine ⟨⟨l,hl u hu,hl v hv⟩,?_⟩
  change (∑ i, (m * (m*l)) i • d.W i) = d.W j
  rw [Finset.sum_eq_single j]
  · have he : m j = q := by
      change d.toCoefficients.alpha (hyperplaneInput η b).val j = q
      rw [Coefficients.alpha_hyperplaneInput_apply,← hq,dotProduct_smul,dotProduct_comm b,hb,smul_eq_mul,mul_one]
    rw [Pi.mul_apply,Pi.mul_apply,he,show l j = (q*q)⁻¹ from if_pos rfl,← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero hq0 hq0),one_smul]
  · intro i _ hne
    rw [Pi.mul_apply,Pi.mul_apply,show l i = 0 from if_neg hne,mul_zero,mul_zero,zero_smul]
  · simp

#print axioms square_lift
end R21.Terminal
