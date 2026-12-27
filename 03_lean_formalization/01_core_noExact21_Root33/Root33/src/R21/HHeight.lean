import R21.HSameV
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

noncomputable def param (F : Plane A) (j : Fin 21) := F.Y (A.observed j) / F.X (A.observed j)
noncomputable def heightValue {A : Axes d c e ξ i} (H : Data d c e ξ i η) (j : Fin 21) :=
  (H.a ⬝ᵥ (d.U j *ᵥ η)) / A.primary j η

theorem param_inv (j : Fin 21) : param F j = (invParam F j)⁻¹ := by
  rw [param,invParam,inv_div]

theorem read_nonzero (H : Data d c e ξ i η) (ht : F.Z η ≠ 0)
    (j : Fin 21) (hj : F.InMix j) : H.f ⬝ᵥ (d.V j *ᵥ H.inputAxis) ≠ 0 := by
  have hf : H.f ⬝ᵥ (d.V F.k *ᵥ A.x) ≠ 0 := by
    intro hz
    exact H.hp.2.2.1.ne_zero 1 (two_zeros F.B H.f η H.hp.2.1
      (by rw [F.h0,H.hfp]) (by rw [F.h1];exact hz) ht)
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  rw [hx,mulVec_smul,F.mixed_expand j hj,dotProduct_smul,dotProduct_add,
    dotProduct_smul,dotProduct_smul,H.hfp,smul_zero,zero_add,smul_eq_mul,smul_eq_mul]
  exact mul_ne_zero hq (mul_ne_zero hj.2.2.1 hf)

theorem height_eq (ht : V.P η) (H : Data d c e ξ i η)
    (j k : Fin 21) (hj : F.InMix j) (hk : F.InMix k)
    (hc : F.correction j = F.correction k) (hp : param F j = param F k) :
    heightValue (A := A) H j = heightValue (A := A) H k := by
  have hi : invParam F j = invParam F k := by rwa [param_inv,param_inv,_root_.inv_inj] at hp
  obtain ⟨q,hq,hV⟩ := V.same_proportion j k hj hk hc hi
  let w : PlaneV H.y := ⟨c.last,(dotProduct_comm _ _).trans H.hsy⟩
  have h1 := H.raw_read w j
  have h2 := H.raw_read w k
  simp only [hV,mulVec_smul,dotProduct_smul,smul_eq_mul] at h1
  have hn := read_nonzero H (V.valid η ht).2.2.1 k hk
  rw [heightValue,heightValue,div_eq_div_iff (V.good η ht j hj.2.2.2) (V.good η ht k hk.2.2.2)]
  apply mul_left_cancel₀ (mul_ne_zero hq hn)
  change q * (H.f ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ H.a))) *
      ((H.a ⬝ᵥ (d.U j *ᵥ η)) * (w.val ⬝ᵥ (d.U k *ᵥ η))) =
    q * (H.f ⬝ᵥ (d.V k *ᵥ (H.J.val *ᵥ H.a))) *
      ((H.a ⬝ᵥ (d.U k *ᵥ η)) * (w.val ⬝ᵥ (d.U j *ᵥ η)))
  linear_combination (q * (H.a ⬝ᵥ (d.U j *ᵥ η))) * h2 - (H.a ⬝ᵥ (d.U k *ᵥ η)) * h1

#print axioms read_nonzero
#print axioms height_eq
end Variation
end Plane
end Axes
end R21.Solo
