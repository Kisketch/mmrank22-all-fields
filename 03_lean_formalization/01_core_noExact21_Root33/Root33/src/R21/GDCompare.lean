import R21.GDEquations

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

open R21.Flat

theorem square_word (hn : η ≠ 0) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hya : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y) :
    ∃ (w : firstD d η) (c : K), c ≠ 0 ∧ ∀ T : Mat K,
      trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) =
      c * (((↑(J⁻¹) : Mat K) *ᵥ (T *ᵥ y)) ⬝ᵥ y) := by
  have ha : a ≠ 0 := fun e => hya (by rw [e,dotProduct_zero])
  have hy : y ≠ 0 := fun e => hya (by rw [e,zero_dotProduct])
  obtain ⟨w,hw⟩ : ∃ w : firstD d η, d.conductorMatrix (coordinateHyperplane η) w
      (hyperplaneInput η a) ≠ 0 := by
    by_contra! he
    have hh (C : Mat K) (hc : C ∈ envelope d η) : a ᵥ* C = 0 := by
      unfold envelope at hc
      rw [d.conductorPhysicalSpace_eq_span_hyperplane η hn] at hc
      induction hc using Submodule.span_induction with
      | mem X hx =>
        obtain ⟨⟨w,u⟩,rfl⟩ := hx
        rw [d.conductorMatrix_hyperplane_reciprocity η hn w u a,he w,vecMul_zero]
      | zero => simp
      | add x z _ _ hx hz => rw [vecMul_add,hx,hz,add_zero]
      | smul c x _ hx => rw [vecMul_smul,hx,smul_zero]
    have hz := hh _ (square_mem J a y ha hy ht h y (Or.inl rfl))
    have hq := congrArg (fun v => v ᵥ* J.val) hz
    rw [vecMul_vecMul,square,vecMulVec_mul,vecMul_vecMul,Units.inv_mul,vecMul_one,
      vecMul_vecMulVec,zero_vecMul,dotProduct_comm] at hq
    exact smul_ne_zero hya hy hq
  obtain ⟨c,hc⟩ := block_top d η hn J a y hy h w
  let A := d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)
  have he : A = c • vecMulVec y (y ᵥ* (↑(J⁻¹) : Mat K)) := by
    have hh := congrArg (fun D : Mat K => D * (↑(J⁻¹) : Mat K)) hc
    simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.smul_mul,vecMulVec_mul] using hh
  refine ⟨w,c,fun heq => hw (by rw [heq,zero_smul] at he;exact he),?_⟩
  intro T
  change trace (T * A) = _
  rw [he,Matrix.mul_smul,trace_smul,mul_vecMulVec,trace_vecMulVec,smul_eq_mul,
    dotProduct_comm (T *ᵥ y),← dotProduct_mulVec,dotProduct_comm y]

theorem invisible (hn : η ≠ 0) (hg : W72Generic d η)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0) (h : AxisForm d η J a y)
    (w : firstD d η) (s : K) (hs : s ≠ 0)
    (htr : ∀ T : Mat K, trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) =
      s * (((↑(J⁻¹) : Mat K) *ᵥ (T *ᵥ y)) ⬝ᵥ y))
    (k : Fin 21) (hk : d.U k *ᵥ η ∈ K ∙ y)
    (hv : ∀ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η k T ∈ K ∙ η) :
    ∃ v : ProfileCol K, ∀ T, d.toCoefficients.physicalContraction η k T =
      trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) • v := by
  obtain ⟨r,hrk⟩ := Submodule.mem_span_singleton.mp hk
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  have hr0 : r ≠ 0 := by
    intro hz
    have hh := hl k
    rw [← hrk,hz,zero_smul,dotProduct_zero] at hh
    exact zero_ne_one hh
  have read (T : Mat K) : d.toCoefficients.physicalContraction η k T =
      r • (d.V k *ᵥ (T *ᵥ y)) := by
    rw [Coefficients.physicalContraction_apply,← hrk,mulVec_smul,mulVec_smul]
  obtain ⟨t,hty⟩ := exists_dotProduct_eq_one _ hy
  have hz (z : ProfileCol K) (hz : z ⬝ᵥ y = 0) :
      d.V k *ᵥ (J.val *ᵥ z) ∈ Submodule.span K {η} := by
    have hh := hv _ (alt_mem d η J (fun C hC => (h C hC).1) z t)
    rw [read,← mulVec_mulVec,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,hty,hz,one_smul,zero_smul,sub_zero] at hh
    simpa only [inv_smul_smul₀ hr0] using (Submodule.span K {η}).smul_mem r⁻¹ hh
  have hread := axis_compress_read d η hg k J y t hty hz
  let v := (r/s) • (d.V k *ᵥ (J.val *ᵥ t))
  have hrepr (T : Mat K) : d.toCoefficients.physicalContraction η k T =
      trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) • v := by
    unfold v
    rw [read,hread (T *ᵥ y),htr,smul_smul,smul_smul]
    congr 1
    field_simp
  exact ⟨v,hrepr⟩

theorem same_axis (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (hdir : MatrixDirectionGeneric d.U η)
    (ξ : Fin 21) (hξ : 2 ≤ (d.U ξ).rank)
    (i : Fin 21) (y : ProfileCol K) (hξy : d.U ξ *ᵥ η ∈ K ∙ y) (hi : d.U i *ᵥ η ∈ K ∙ y) :
    d.U ξ = d.U i := by
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := d.exists_normalizing_row η hn h1
  have hne : d.U ξ *ᵥ η ≠ 0 := by
    intro hz;have hh := hl ξ;rw [hz,dotProduct_zero] at hh;exact zero_ne_one hh
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hξy
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hi
  have he : d.U ξ *ᵥ η = d.U i *ᵥ η := by
    apply eq_of_collinear_of_dotProduct_eq_one l _ _ (hl ξ) (hl i)
    intro a b
    rw [← hr,← hs,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    ring
  exact rigid_direction _ _ η hne he (hdir ξ i (fun a b => by rw [he,mul_comm])) hξ
end R21.GD
