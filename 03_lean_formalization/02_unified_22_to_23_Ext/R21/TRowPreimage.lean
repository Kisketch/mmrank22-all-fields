import R21.TEnvelopeSplit
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem row_preimage (hn : η ≠ 0) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (h : AxisForm d η J a y) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) {k : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (w : firstD d η) (hw : w.val k = 0) :
    c.last ᵥ* sliceMap d η w ((↑(J⁻¹) : Mat K) *ᵥ e.first) = 0 := by
  let A := sliceMap d η w
  let t := (↑(J⁻¹) : Mat K) *ᵥ e.first
  have hr (u v) : u ᵥ* A v = v ᵥ* A u :=
    d.conductorMatrix_hyperplane_reciprocity η hn w v u
  have hz : A c.last *ᵥ e.first = 0 := by
    have hh (v : ProfileCol K) : v ⬝ᵥ (A c.last *ᵥ e.first) = 0 := by
      rw [dotProduct_mulVec,hr,← dotProduct_mulVec]
      apply common_zero c e hk he
      rw [show A v = d.conductorMatrix _ w (hyperplaneInput η v) from rfl,
        gamma_conductorMatrix,Pi.mul_apply,hw,mul_zero]
    funext i
    simpa using hh (Pi.single i 1)
  have hm : A c.last ∈ envelope d η := by
    change d.toCoefficients.gamma (A c.last) ∈ d.toCoefficients.alphaOn (coordinateHyperplane η) * firstD d η
    rw [show A c.last = d.conductorMatrix _ w (hyperplaneInput η c.last) from rfl,gamma_conductorMatrix]
    exact Submodule.mul_mem_mul ⟨_,(hyperplaneInput η c.last).property,rfl⟩ w.property
  have hj : (c.last ᵥ* A t) ᵥ* J.val = 0 := by
    rw [hr,vecMul_vecMul,← mulVec_transpose,(h _ hm).1,← mulVec_mulVec]
    unfold t
    rw [show J.val *ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) = e.first by rw [mulVec_mulVec,Units.mul_inv,one_mulVec],hz]
  have h' := congrArg (fun z => z ᵥ* (↑(J⁻¹) : Mat K)) hj
  rwa [vecMul_vecMul,Units.mul_inv,vecMul_one,zero_vecMul] at h'

theorem row_vanish (c : PhysicalAtom d.rotate) (w : firstD d η)
    (l : ProfileCol K) (hl : c.last ᵥ* sliceMap d η w l = 0)
    {i : Fin 21} (hi : i ∈ c.support) (hwi : w.val i ≠ 0) :
    l ⬝ᵥ (d.U i *ᵥ η) = 0 := by
  obtain ⟨v,_,hv⟩ := next_row c i hi
  have hz : d.toCoefficients.gamma (sliceMap d η w l) i = 0 := by
    change trace (d.W i * sliceMap d η w l) = 0
    rw [hv,vecMulVec_mul,hl,vecMulVec_zero,trace_zero]
  rw [sliceMap,LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,
    Coefficients.alpha_hyperplaneInput_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_right hwi

#print axioms row_preimage
#print axioms row_vanish
end R21.Pole
