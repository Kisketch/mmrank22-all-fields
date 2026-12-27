import R21.HSoloData
import R21.GDEquations
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Data
variable (H : Data d c e ξ i η)

noncomputable abbrev inputAxis := H.J.val *ᵥ H.a
noncomputable abbrev secondAxis := H.J.val *ᵥ c.last

theorem y_ne : H.y ≠ 0 := fun he => H.ha (by rw [he,zero_dotProduct])

theorem x_ne : H.inputAxis ≠ 0 := fun he => H.hxi (by rw [show H.J.val *ᵥ H.a = 0 from he,mulVec_zero])

theorem raw_pair :
    PairEq d η H.J H.a H.y H.h H.f (fun j => (↑((H.u j)⁻¹) : K) * H.z.val j) :=
  pair_raw d η H.u H.J H.a H.y H.h H.f _ H.hp

theorem raw_read (w : PlaneV H.y) :
    R21.Joint.OneRead d η H.J H.a H.h H.f w.val (H.A w).val (H.B w).val := by
  intro j
  have hh := H.hobs w j
  simp only [rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,dotProduct_smul,smul_eq_mul] at hh
  apply mul_left_cancel₀ (Units.ne_zero ((H.u j)⁻¹))
  rw [mul_zero]
  linear_combination hh

theorem dense_in (w : ProfileCol K) (j : Fin 21)
    (hj : H.a ⬝ᵥ (d.U j *ᵥ η) = 0) (hw : w ⬝ᵥ (d.U j *ᵥ η) = 0) :
    d.V j *ᵥ (H.J.val *ᵥ w) = 0 := by
  have he (u : ProfileCol K) (hu : u ⬝ᵥ (d.U j *ᵥ η) = 0) :
      u ⬝ᵥ ((d.rescale H.u).U j *ᵥ η) = 0 := by
    change u ⬝ᵥ (((↑((H.u j)⁻¹) : K) • d.U j) *ᵥ η) = 0
    rw [smul_mulVec,dotProduct_smul,hu,smul_zero]
  exact zero_read H.hn ((w72_generic_rescale d H.u η).mpr H.hg) H.core H.hf H.ht H.J H.a H.y
    (fun h => H.ha (by rw [h,dotProduct_zero])) H.y_ne H.hax j (he _ hj) w (he _ hw)

theorem anchor_eval (j : Fin 21) (hj : j ∈ c.support) (w : ProfileCol K) :
    H.h ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ w)) =
      (w ⬝ᵥ (d.U j *ᵥ η)) * ((↑((H.u j)⁻¹) : K) * H.z.val j) := by
  have hh := H.raw_pair.2.2.2 j w
  obtain ⟨n,hn⟩ := c.U_mem hj
  change vecMulVec c.first n = d.V j at hn
  have hz : H.f ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0 := by
    rw [← hn,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,H.hfp,smul_zero]
  rwa [show H.f ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ H.a)) = 0 from hz,mul_zero,add_zero] at hh

theorem anchor_weight (j : Fin 21) (hj : j ∈ c.support) :
    (↑((H.u j)⁻¹) : K) * H.z.val j ≠ 0 := by
  intro hz
  obtain ⟨v,hv⟩ := c.exists_basis
  let t : c.support := ⟨j,hj⟩
  have hV : d.V j = vecMulVec c.first (v t) := hv t
  obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ (v.ne_zero t)
  have hh := H.anchor_eval j hj ((↑(H.J⁻¹) : Mat K) *ᵥ q)
  rw [show H.J.val *ᵥ ((↑(H.J⁻¹) : Mat K) *ᵥ q) = q by rw [mulVec_mulVec,Units.mul_inv,one_mulVec],
    hz,mul_zero,hV,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_comm (v t),hq,one_smul] at hh
  exact H.hh hh

theorem anchor_active (j : Fin 21) (hj : j ∈ c.support) (hs : c.last ⬝ᵥ (d.U j *ᵥ η) ≠ 0) :
    d.V j *ᵥ H.secondAxis ≠ 0 := by
  intro h0
  have hh := H.anchor_eval j hj c.last
  rw [show d.V j *ᵥ (H.J.val *ᵥ c.last) = 0 from h0,dotProduct_zero] at hh
  exact mul_ne_zero hs (H.anchor_weight j hj) hh.symm

#print axioms raw_pair
#print axioms raw_read
#print axioms dense_in
#print axioms anchor_active
end Data
end R21.Solo
