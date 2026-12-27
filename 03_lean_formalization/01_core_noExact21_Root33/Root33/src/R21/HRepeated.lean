import R21.HExtra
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

theorem primary_p (j : Fin 21) (hj : j ∈ c.support) : A.primary j c.first ≠ 0 := by
  change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val j ≠ 0 at hj
  rw [Coefficients.alpha_hyperplaneInput_apply] at hj
  exact hj

theorem off_p (hd : R21.Joint.Dense (F.At p))
    (j : Fin 21) (hne : j ≠ i) (hx : F.X (A.observed j) ≠ 0) :
    A.primary j c.first = 0 := by
  by_contra hn
  have hj : j ∈ c.support := by
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val j ≠ 0
    rw [Coefficients.alpha_hyperplaneInput_apply]
    exact hn
  obtain ⟨t,_,_,_,_,H,_⟩ := hd 1 one_ne_zero
  obtain ⟨q,hq,he⟩ := H.x_fixed A.x A.hx A.hW
  have h0 : d.V j *ᵥ H.inputAxis = 0 := H.hkill _ hj hne
  rw [he,mulVec_smul] at h0
  exact hx (by rw [observed,(smul_eq_zero.mp h0).resolve_left hq,map_zero])

theorem repeated_slope (hd : R21.Joint.Dense (F.At p))
    (j : Fin 21) (hj : j ≠ i) (hz : F.Z (A.observed j) = 0)
    (hx : F.X (A.observed j) ≠ 0) (hy : F.Y (A.observed j) = 0) (ha : A.primary j ≠ 0) :
    ∃ L : Form K, ∀ t, A.primary i t ≠ 0 → A.slope t = L t := by
  have hclear : A.cleared j = 0 := by
    apply dense_poly hd
    intro t ht
    obtain ⟨_,hg,ht,H,E,_,_,_,he⟩ := ht
    have hh := he j
    simp only [hz,hy,zero_mul,sub_zero,mul_zero] at hh
    rw [clear_offset _ _ _ hg,(mul_eq_zero.mp hh).resolve_right (mul_ne_zero hx ht),mul_zero]
  have hp := primary_p (A := A) i A.hi
  have hon : OnPlane (A.primary i) (poly (A.primary j)) := by
    by_contra hn
    obtain ⟨r,hr⟩ := proportional _ _ c.first hp hn
    have hr0 := hr c.first
    rw [F.off_p hd j hj hx] at hr0
    have he := (mul_eq_zero.mp hr0.symm).resolve_right hp
    exact ha (LinearMap.ext fun t => by rw [hr,he,zero_mul];rfl)
  have hdiv (t) (ht : A.primary i t = 0) : eval t (A.along i) = 0 := by
    by_contra hn
    obtain ⟨u,hu,hne⟩ := plane_product (show OnPlane (A.primary i) (A.along i) from ⟨t,ht,hn⟩) hon
    have hh := congrArg (eval u) hclear
    rw [cleared,map_sub,map_mul,poly_eval,hu,zero_mul,zero_sub,map_zero,neg_eq_zero] at hh
    exact hne hh
  let t := (A.primary i c.first)⁻¹ • c.first
  have ht : A.primary i t = 1 := by unfold t; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp]
  obtain ⟨L,hL⟩ := Samples.divide_minor (readForm (d.U ξ) A.n) (readForm (d.U i) A.m)
    (readForm (d.U ξ) A.m) (readForm (d.U i) A.n) (A.primary i) t ht
    (by intro u hu;have hh := hdiv u hu;simpa only [along,map_sub,map_mul,poly_eval] using hh)
  refine ⟨L,?_⟩
  intro u hu
  change (A.side u ⬝ᵥ (d.U i *ᵥ u)) / A.primary i u = L u
  rw [div_eq_iff hu,← along_eval,along,map_sub,map_mul,map_mul,poly_eval,poly_eval,poly_eval,poly_eval,hL,mul_comm]

#print axioms primary_p
#print axioms off_p
#print axioms repeated_slope
end Plane
end Axes
end R21.Solo
