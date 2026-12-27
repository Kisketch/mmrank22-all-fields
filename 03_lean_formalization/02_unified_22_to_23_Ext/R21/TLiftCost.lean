import R21.TPair
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

noncomputable def pairWords (d : Alg21 K) (η u v : ProfileCol K) : Words K :=
  let B := d.toCoefficients.betaInto (coordinateHyperplane η)
  B.comap (LinearMap.mulLeft K (input d η u)) ⊓ B.comap (LinearMap.mulLeft K (input d η v))

noncomputable def synthW (d : Alg21 K) : (Fin 21 → K) →ₗ[K] Mat K := Fintype.linearCombination K d.W

theorem lift_cost (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (z : second d η) (hz : z ≠ 0) (t x y : ProfileCol K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : bundle d η z t = vecMulVec x y)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) :
    4 ≤ finrank K (pairWords d η u v) := by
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
  exact (show 4 ≤ finrank K f.range + finrank K f.ker from Nat.add_le_add h3 h1).trans hh.le

#print axioms lift_cost
end R21.Joint
