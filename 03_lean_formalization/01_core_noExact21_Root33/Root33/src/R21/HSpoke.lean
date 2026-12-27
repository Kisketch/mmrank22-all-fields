import R21.HRaw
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

theorem translate_eqs (w : ProfileCol K)
    (he : GD.Eqs (d.rescale H.u) η H.inputAxis H.J H.f c.last w) :
    GD.Eqs d η H.inputAxis H.J H.f c.last w := by
  obtain ⟨D,R,P,Q,hD,hR,hP,hQ,hi,h1,h2⟩ := he
  refine ⟨D,R,P,Q,hD,hR,hP,hQ,hi,?_,?_⟩
  · intro j
    have hh := h1 j
    simp only [rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,dotProduct_smul,smul_eq_mul] at hh
    apply mul_left_cancel₀ (Units.ne_zero ((H.u j)⁻¹))
    linear_combination hh
  intro j
  have hh := h2 j
  simp only [rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,dotProduct_smul,smul_eq_mul] at hh
  apply mul_left_cancel₀ (Units.ne_zero ((H.u j)⁻¹))
  linear_combination hh

theorem spoke (w D R P Q : ProfileCol K)
    (h1 : ∀ j, (D ⬝ᵥ (d.V j *ᵥ H.inputAxis)) * (c.last ⬝ᵥ (d.U j *ᵥ η)) =
      (R ⬝ᵥ (d.V j *ᵥ H.inputAxis)) * (w ⬝ᵥ (d.U j *ᵥ η)))
    (h2 : ∀ j, (c.last ⬝ᵥ (d.U j *ᵥ η)) * (H.f ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ w)) + P ⬝ᵥ (d.V j *ᵥ H.inputAxis)) =
      (w ⬝ᵥ (d.U j *ᵥ η)) * (H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) + Q ⬝ᵥ (d.V j *ᵥ H.inputAxis)))
    (j : Fin 21) (hz : c.last ⬝ᵥ (d.U j *ᵥ η) = 0) (hw : w ⬝ᵥ (d.U j *ᵥ η) ≠ 0) :
    R ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0 ∧
    H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) + Q ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0 ∧
    H.h ⬝ᵥ (d.V j *ᵥ H.secondAxis) = 0 := by
  have hh := h1 j
  have ht := h2 j
  rw [hz,mul_zero] at hh
  rw [hz,zero_mul] at ht
  refine ⟨(mul_eq_zero.mp hh.symm).resolve_right hw,(mul_eq_zero.mp ht.symm).resolve_left hw,?_⟩
  have he := H.raw_pair.2.2.2 j c.last
  rw [dotProduct_comm H.y,H.hsy,zero_mul,add_zero,hz,zero_mul] at he
  exact he

theorem fixed_axis_pair (g : ProfileCol K) (hgi : g ⬝ᵥ (d.V i *ᵥ H.inputAxis) = 0) :
    g ⬝ᵥ c.first = 0 := by
  obtain ⟨n,hn⟩ := c.U_mem H.hi
  change vecMulVec c.first n = d.V i at hn
  have hne : d.V i *ᵥ H.inputAxis ≠ 0 := H.hxi
  rw [← hn,vecMulVec_mulVec,op_smul_eq_smul] at hgi hne
  rw [dotProduct_smul,smul_eq_mul] at hgi
  exact (mul_eq_zero.mp hgi).resolve_left (fun h0 => hne (by rw [h0,zero_smul]))

#print axioms translate_eqs
#print axioms spoke
#print axioms fixed_axis_pair
end Data
end R21.Solo
