import R21.HDecompose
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

theorem traced (M : Mat K) (t : ProfileCol K) (ht : V.P t) :
    F.X t * (A.across t ⬝ᵥ (M *ᵥ A.x)) =
      V.δ t * (mixedSum F (d.toCoefficients.gamma M) t + outsideSum F (d.toCoefficients.gamma M) t) := by
  have hh := congrArg (fun B : Mat K => trace (B * M)) (test_sum (A := A) t (A.across t) F.X)
  rw [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,
    vecMulVec_mul,trace_vecMulVec,dotProduct_comm A.x,← dotProduct_mulVec] at hh
  rw [← hh,← V.sum_decomp t ht]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  rfl

include V in
theorem kill_mixed (M : Mat K) (hx : M *ᵥ A.x = 0) :
    mixedSum F (d.toCoefficients.gamma M) = 0 := by
  let g := d.toCoefficients.gamma M
  have hh : ∀ t, V.P t → outsideSum F g t = (-mixedSum F g) t := by
    intro t ht
    have he := V.traced M t ht
    rw [hx,dotProduct_zero,mul_zero] at he
    have hz : mixedSum F g t + outsideSum F g t = 0 :=
      (mul_eq_zero.mp he.symm).resolve_left (V.nz t ht)
    rw [LinearMap.neg_apply]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hz)
  have h0 := (V.order_two g).no_linear V.dense (-mixedSum F g)
    (by rw [LinearMap.neg_apply,sum_at_p,neg_zero]) hh
  exact neg_eq_zero.mp (LinearMap.ext h0)

theorem mixed_extend (g l m : Fin 21 → K) (r s : K)
    (hg : ∀ j, F.InMix j → g j = r*l j+s*m j)
    (hl : mixedSum F l = 0) (hm : mixedSum F m = 0) :
    mixedSum F g = 0 := by
  have he : mixedSum F g = r • mixedSum F l + s • mixedSum F m := by
    rw [mixedSum,mixedSum,mixedSum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : F.InMix j
    · rw [hg j hj,add_smul,smul_smul,smul_smul]
    simp [mixedForm,hj]
  rw [he,hl,hm,smul_zero,smul_zero,zero_add]

#print axioms traced
#print axioms kill_mixed
#print axioms mixed_extend
end Variation
end Plane
end Axes
end R21.Solo
