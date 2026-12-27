import R21.TSecondImage
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem kernel_basis (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hc : c.F = coordinateHyperplane η)
    (J : (Mat K)ˣ) (a y h f l : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (ζ : Fin 21 → K) (hpair : PairEq d η J a y h f ζ)
    (A B : Module.End K (PlaneV y))
    (hobs : ∀ z, OneRead d η J a h f z.val (A z).val (B z).val)
    (hl : l ≠ 0) (hyl : y ⬝ᵥ l = 0)
    (hB : ∀ v, ∃ q : K, (B v).val = q • l) :
    ∃ v : PlaneV y, B v = 0 ∧ LinearIndependent K ![(A v).val,v.val] := by
  have hd := finrank_coordinateHyperplane_add_one y hy
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (PlaneV y) = 2 := Nat.add_right_cancel hd
  let L : PlaneV y := ⟨l,hyl⟩
  have hle : B.range ≤ Submodule.span K {L} := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨q,hq⟩ := hB v
    exact Submodule.mem_span_singleton.mpr ⟨q,Subtype.ext hq.symm⟩
  have hb := Submodule.finrank_mono hle
  rw [finrank_span_singleton (show L ≠ 0 from fun h => hl (congrArg Subtype.val h))] at hb
  have hk : B.ker ≠ ⊥ := by
    intro h0
    have hdim := B.finrank_range_add_finrank_ker
    rw [h0,finrank_bot,h2] at hdim
    omega
  obtain ⟨v,hv,hv0⟩ := B.ker.ne_bot_iff.mp hk
  have hzero : B v = 0 := hv
  refine ⟨v,hzero,?_⟩
  rw [linearIndependent_fin2]
  refine ⟨fun he => hv0 (Subtype.ext he),?_⟩
  intro r hrv
  change r • v.val = (A v).val at hrv
  have heig : A v = r • v := Subtype.ext hrv.symm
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


#print axioms kernel_basis
end R21.Pole
