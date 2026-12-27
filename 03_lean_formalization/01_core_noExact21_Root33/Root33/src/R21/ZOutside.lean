import R21.CYBase
import R21.GDTwoEq
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem outside_support (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (a y : ProfileCol K) (b : PhysicalAtom d) (hb : a ⬝ᵥ b.first = 0)
    (w : firstD d η) (hw : input d η a * w.val ≠ 0) :
    ∃ j, w.val j ≠ 0 ∧ a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 ∧ d.U j *ᵥ η ∉ K ∙ y := by
  let M := d.toCoefficients.alphaOn (coordinateHyperplane η)
  let v := input d η a * w.val
  have h1 := c.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  by_contra! hh
  have hsee (i : Fin 21) (hi : v i ≠ 0) :
      a ⬝ᵥ (d.U i *ᵥ η) ≠ 0 ∧ d.U i *ᵥ η ∈ K ∙ y := by
    change d.toCoefficients.alpha (hyperplaneInput η a).val i * w.val i ≠ 0 at hi
    rw [Coefficients.alpha_hyperplaneInput_apply] at hi
    exact ⟨left_ne_zero_of_mul hi,hh i (right_ne_zero_of_mul hi) (left_ne_zero_of_mul hi)⟩
  have hv : IsPointWord M v := by
    apply (isPointWord_iff_constant_on_support M v).mpr
    refine ⟨hw,?_⟩
    rintro _ ⟨A,hA,rfl⟩ i j hi hj
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (hsee i hi).2
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (hsee j hj).2
    have he : d.U i *ᵥ η = d.U j *ᵥ η := by
      apply eq_of_collinear_of_dotProduct_eq_one l _ _ (hl i) (hl j)
      intro a b
      rw [← hr,← hs,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
      ring
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have he' := congrArg Subtype.val hu
    change (hyperplaneInput η u).val = A at he'
    rw [← he',Coefficients.alpha_hyperplaneInput_apply,Coefficients.alpha_hyperplaneInput_apply,he]
  have hD : finrank K (firstD d η) = 2 := congrArg Prod.fst ht
  have hE : finrank K (M * firstD d η) = 4 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) ht
  have hv' : v ∈ d.toCoefficients.gamma.range := MMRank.mem_conductor.mp w.property _
    ⟨_,(hyperplaneInput η a).property,rfl⟩
  obtain ⟨r,hr⟩ := point_unique hD (show 2 < finrank K (M * firstD d η) by rw [hE];decide)
    (b.test_mem_conductor η hn h1) (hv.mem_conductor hv') (b.isPointWord η hn h1) hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have hmem : i ∈ b.support := by
    by_contra he
    have hz : d.toCoefficients.gamma b.test i = 0 := not_ne_iff.mp he
    apply hi
    change v i = 0
    rw [← hr,Pi.smul_apply,hz,smul_zero]
  obtain ⟨n,hU⟩ := b.U_mem hmem
  exact (hsee i hi).1 (by
    change vecMulVec b.first n = d.U i at hU
    rw [← hU,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hb,smul_zero])

#print axioms outside_support
end R21.Terminal
