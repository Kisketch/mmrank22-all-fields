import R21.GDIdentify
import R21.GDTwoEq
import R21.TNormalize

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j : Fin 21}
namespace Column
variable (H : Column d c ξ i j η)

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
    (fun h => H.hya (by rw [h,dotProduct_zero])) H.hy H.hax j (he _ hj) w (he _ hw)

theorem anchor_eval (j : Fin 21) (hj : j ∈ c.support) (w : ProfileCol K) :
    H.h ⬝ᵥ (d.V j *ᵥ (H.J.val *ᵥ w)) =
      (w ⬝ᵥ (d.U j *ᵥ η)) * ((↑((H.u j)⁻¹) : K) * H.z.val j) := by
  have hh := H.raw_pair.2.2.2 j w
  obtain ⟨n,hn⟩ := c.U_mem hj
  change vecMulVec c.first n = d.V j at hn
  have hz : H.f ⬝ᵥ (d.V j *ᵥ H.x) = 0 := by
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

theorem translate_eqs (b w : ProfileCol K)
    (he : GD.Eqs (d.rescale H.u) η H.x H.J H.f b w) :
    GD.Eqs d η H.x H.J H.f b w := by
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

theorem fixed_axis_pair (g : ProfileCol K) (hgi : g ⬝ᵥ (d.V i *ᵥ H.x) = 0) :
    g ⬝ᵥ c.first = 0 := by
  obtain ⟨n,hn⟩ := c.U_mem H.hi
  change vecMulVec c.first n = d.V i at hn
  have hne : d.V i *ᵥ H.x ≠ 0 := H.hxi
  rw [← hn,vecMulVec_mulVec,op_smul_eq_smul] at hgi hne
  rw [dotProduct_smul,smul_eq_mul] at hgi
  exact (mul_eq_zero.mp hgi).resolve_left (fun h0 => hne (by rw [h0,zero_smul]))


theorem from_normal (a : ProfileCol K) (k : Fin 21) :
    a ⬝ᵥ ((d.rescale H.u).U k *ᵥ η) = 0 ↔ a ⬝ᵥ (d.U k *ᵥ η) = 0 := by
  change a ⬝ᵥ (((↑((H.u k)⁻¹) : K) • d.U k) *ᵥ η) = 0 ↔ _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (Units.ne_zero _)

theorem equations [IsAlgClosed K] (hd : MatrixDirectionGeneric d.U η)
    (hξ : 2 ≤ (d.U ξ).rank) (b l : ProfileCol K)
    (hb : b ⬝ᵥ H.y = 0) (hl : l ⬝ᵥ H.y = 0) (hi : LinearIndependent K ![b,l]) :
    Eqs d η H.x H.J H.f b l := by
  have hm : 2 ≤ ((d.rescale H.u).U ξ).rank := by
    change 2 ≤ ((↑((H.u ξ)⁻¹) : K) • d.U ξ).rank
    rwa [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (Units.ne_zero (H.u ξ)⁻¹))]
  have hy : (d.rescale H.u).U ξ *ᵥ η ∈ K ∙ H.y := by
    change ((↑((H.u ξ)⁻¹) : K) • d.U ξ) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ H.hY
  exact H.translate_eqs b l (two_equations H.hn ((w72_generic_rescale d H.u η).mpr H.hg)
    H.core H.hf H.ht H.J H.a H.y H.h H.f H.z.val H.hya H.hp H.hax H.hli
    (direction_units d η H.u hd) ξ hm hy b l (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]) hi)

end Column
end R21.GD
