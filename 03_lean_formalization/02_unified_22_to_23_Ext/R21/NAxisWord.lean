import R21.NPivot
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

theorem same_col (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (y : ProfileCol K)
    (i j : Fin 21) (hi : i ∈ axisSet d η y) (hj : j ∈ axisSet d η y) :
    d.U i *ᵥ η = d.U j *ᵥ η := by
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hj
  apply eq_of_collinear_of_dotProduct_eq_one l _ _ (hl i) (hl j)
  intro a b
  rw [← hr,← hs,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem no_axis_word (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (a y : ProfileCol K) (hya : y ⬝ᵥ a ≠ 0)
    (b : PhysicalAtom d) (hb : a ⬝ᵥ b.first = 0)
    (z : Fin 21 → K) (hz : ∀ i, z i ≠ 0 → i ∈ axisSet d η y)
    (hv : z ∈ d.toCoefficients.gamma.range) : z = 0 := by
  by_contra hne
  let M := d.toCoefficients.alphaOn (coordinateHyperplane η)
  have h1 := core.one_mem
  rw [hf] at h1
  have hp : IsPointWord M z := by
    apply (isPointWord_iff_constant_on_support M z).mpr
    refine ⟨hne,?_⟩
    rintro _ ⟨A,hA,rfl⟩ i j hi hj
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have he' := congrArg Subtype.val hu
    change (hyperplaneInput η u).val = A at he'
    rw [← he',Coefficients.alpha_hyperplaneInput_apply,Coefficients.alpha_hyperplaneInput_apply,
      same_col hn core hf y i j (hz i hi) (hz j hj)]
  have hD : finrank K (firstD d η) = 2 := congrArg Prod.fst ht
  have hE : finrank K (M * firstD d η) = 4 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) ht
  obtain ⟨r,hr⟩ := point_unique hD (show 2 < finrank K (M * firstD d η) by rw [hE];decide)
    (b.test_mem_conductor η hn h1) (hp.mem_conductor hv) (b.isPointWord η hn h1) hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hmem : i ∈ b.support := by
    by_contra he
    have h0 : d.toCoefficients.gamma b.test i = 0 := not_ne_iff.mp he
    apply hi
    change z i = 0
    rw [← hr,Pi.smul_apply,h0,smul_zero]
  obtain ⟨n,hU⟩ := b.U_mem hmem
  change vecMulVec b.first n = d.U i at hU
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (hz i hi)
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  have hs0 : s ≠ 0 := by
    intro h
    have hh := hl i
    rw [← hs,h,zero_smul,dotProduct_zero] at hh
    exact zero_ne_one hh
  have h0 : a ⬝ᵥ (d.U i *ᵥ η) = 0 := by
    rw [← hU,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hb,smul_zero]
  rw [← hs,dotProduct_smul,smul_eq_mul,dotProduct_comm a] at h0
  exact mul_ne_zero hs0 hya h0

#print axioms no_axis_word
end R21.Terminal
