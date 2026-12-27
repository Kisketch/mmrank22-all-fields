import R21.TOperators
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem second_nonzero [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hc : c.F = coordinateHyperplane η)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (ζ : Fin 21 → K) (hpair : PairEq d η J a y h f ζ)
    (A B : Module.End K (PlaneV y))
    (hobs : ∀ z, OneRead d η J a h f z.val (A z).val (B z).val) : B ≠ 0 := by
  intro hzero
  have hd := finrank_coordinateHyperplane_add_one y hy
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (PlaneV y) = 2 := Nat.add_right_cancel hd
  letI : Nontrivial (PlaneV y) := finrank_pos_iff.mp (show 0 < finrank K (PlaneV y) by rw [h2];decide)
  obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue A
  obtain ⟨v,hv⟩ := hr.exists_hasEigenvector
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
    apply hv.2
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
    have heig : A v = r • v := hv.apply_eq_smul
    rw [hzero,heig] at hz
    simp only [LinearMap.zero_apply,Submodule.coe_zero,Submodule.coe_smul,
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

theorem two_columns [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0) (hj : J.val ∈ pencil d η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil d η) :
    ∃ (h f : ProfileCol K) (z : second d η) (A B : Module.End K (PlaneV y)),
      z ≠ 0 ∧ PairEq d η J a y h f z.val ∧ B ≠ 0 ∧
      ∀ v, OneRead d η J a h f v.val (A v).val (B v).val := by
  obtain ⟨h,f,z,hz,hp⟩ := pair_equations d η hn ht J a y ha hy hj hr
  have haxis := axis_of_pencil d η hn J a y hy hj hr
  have he : (profile d η).2.1 = 4 := by rw [ht]
  obtain ⟨A,B,hw⟩ := choose_operators d η J a y h f
    (observation d η hn c hf he J a y h f ha hy haxis hp.1 hp.2.1 hp.2.2.1)
  exact ⟨h,f,z,A,B,hz,hp,second_nonzero d η hn c hf J a y h f ha hy z.val hp A B hw,hw⟩

#print axioms second_nonzero
#print axioms two_columns
end R21.Joint
