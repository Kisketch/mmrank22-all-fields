import R21.TEnvelopeSplit
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem erase_square (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) {k j : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (hj : j ∈ e.support) (hne : j ≠ k) (hz : a ⬝ᵥ (d.U j *ᵥ η) = 0)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0) :
    c.last ⬝ᵥ (d.U j *ᵥ η) = 0 ∧ ∃ l, sliceMap d η w l = square J (d.U j *ᵥ η) := by
  have h0 := e.weighted_product ⟨j,hj⟩ ⟨k,he⟩
  rw [if_neg (fun h => hne (congrArg Subtype.val h.symm)),zero_smul] at h0
  have hW : d.W k * d.U j = 0 := (smul_eq_zero.mp h0).resolve_left hj
  have hm : d.W k *ᵥ (d.U j *ᵥ η) = 0 := by rw [mulVec_mulVec,hW,zero_mulVec]
  have hs : c.last ⬝ᵥ (d.U j *ᵥ η) = 0 := by
    obtain ⟨u,hu,hu'⟩ := next_row c k hk
    rw [hu',vecMulVec_mulVec,op_smul_eq_smul] at hm
    exact (smul_eq_zero.mp hm).resolve_right hu
  have hb := common b c e hk he
  obtain ⟨l,r,hl⟩ := split_envelope hn core hf ht b hb w hw hfree (square J (d.U j *ᵥ η))
    (square_mem J a y ha hy ht h _ (Or.inr (by rwa [dotProduct_comm])))
  have hg := congrArg (fun C => d.toCoefficients.gamma C k) hl
  have ht0 : d.toCoefficients.gamma (square J (d.U j *ᵥ η)) k = 0 := by
    change trace (d.W k * square J (d.U j *ᵥ η)) = 0
    rw [square,mul_vecMulVec,hm,zero_vecMulVec,trace_zero]
  rw [sliceMap,LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,hw,mul_zero,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,ht0,zero_add,smul_eq_mul] at hg
  have hr := (mul_eq_zero.mp hg.symm).resolve_right (show d.toCoefficients.gamma b.test k ≠ 0 from hb)
  exact ⟨hs,l,by rwa [hr,zero_smul,add_zero] at hl⟩

#print axioms erase_square
end R21.Pole
