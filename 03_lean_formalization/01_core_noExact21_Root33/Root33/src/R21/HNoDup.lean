import R21.HDichotomy
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}

namespace Data
variable (H : Data d c e ξ i η)
include H in
theorem no_dup (j k : Fin 21) (q : K) (hq : q ≠ 0)
    (he : d.V j = q • d.V k) (hn : H.f ⬝ᵥ (d.V k *ᵥ H.inputAxis) ≠ 0)
    (hk : H.a ⬝ᵥ (d.U k *ᵥ η) ≠ 0) : j = k := by
  let b := H.a ⬝ᵥ (d.U k *ᵥ η)
  let a := H.a ⬝ᵥ (d.U j *ᵥ η)
  have hp (w : PlaneV H.y) :
      b * (w.val ⬝ᵥ (d.U j *ᵥ η)) = a * (w.val ⬝ᵥ (d.U k *ᵥ η)) := by
    have h1 := H.raw_read w j
    have h2 := H.raw_read w k
    simp only [he,smul_mulVec,dotProduct_smul,smul_eq_mul] at h1
    apply mul_left_cancel₀ (mul_ne_zero hq hn)
    unfold a b
    unfold inputAxis
    linear_combination (H.a ⬝ᵥ (d.U k *ᵥ η)) * h1 - (q*(H.a ⬝ᵥ (d.U j *ᵥ η))) * h2
  have hu : b • (d.U j *ᵥ η) = a • (d.U k *ᵥ η) := by
    funext l
    let u : ProfileCol K := Pi.single l 1
    let r := (H.y ⬝ᵥ u) / (H.y ⬝ᵥ H.a)
    have h0 : H.y ⬝ᵥ (u - r • H.a) = 0 := by
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,show r * _ = _ from div_mul_cancel₀ _ H.ha,sub_self]
    have hh := hp ⟨_,h0⟩
    change b * ((u - r • H.a) ⬝ᵥ _) = a * ((u - r • H.a) ⬝ᵥ _) at hh
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,u,single_dotProduct,one_mul] at hh
    simp only [Pi.smul_apply,smul_eq_mul]
    unfold a b at hh ⊢
    linear_combination hh
  let T := (d.rescale H.u).toCoefficients.physicalContraction η
  have hT : (b * ((H.u k)⁻¹).val) • T j = (a * ((H.u j)⁻¹).val * q) • T k := by
    apply LinearMap.ext
    intro N
    change (b * ((H.u k)⁻¹).val) • (d.V j *ᵥ (N *ᵥ ((((H.u j)⁻¹).val • d.U j) *ᵥ η))) =
      (a * ((H.u j)⁻¹).val * q) • (d.V k *ᵥ (N *ᵥ ((((H.u k)⁻¹).val • d.U k) *ᵥ η)))
    simp only [he,smul_mulVec,mulVec_smul]
    have hh := congrArg (fun z => d.V k *ᵥ (N *ᵥ z)) hu
    simp only [mulVec_smul] at hh
    linear_combination (norm := module) (((H.u k)⁻¹).val * ((H.u j)⁻¹).val * q) • hh
  by_contra hne
  have hl : LinearIndependent K ![T j,T k] := by
    have hin : Function.Injective (![j,k] : Fin 2 → Fin 21) := by
      intro x y heq
      fin_cases x <;> fin_cases y <;> first | rfl | exact (hne heq).elim | exact (hne heq.symm).elim
    rw [show ![T j,T k] = T ∘ ![j,k] by funext r;fin_cases r <;> rfl]
    exact H.hli.comp ![j,k] hin
  have h0 := (LinearIndependent.pair_iff.mp hl (b * ((H.u k)⁻¹).val) (-(a * ((H.u j)⁻¹).val * q)) (by rw [neg_smul,← sub_eq_add_neg];exact sub_eq_zero.mpr hT)).1
  exact mul_ne_zero hk (Units.ne_zero (H.u k)⁻¹) h0

#print axioms no_dup
end Data
end R21.Solo
