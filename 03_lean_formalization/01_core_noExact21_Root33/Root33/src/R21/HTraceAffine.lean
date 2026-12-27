import R21.HAffineHeight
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

theorem affine_read (ht : V.P η) (H : Data d c e ξ i η) (E : Relations A H)
    (a b : K) (hs : H.secondAxis = a • F.z + b • A.x) :
    ∃ r s : K, ∀ j, F.InMix j → H.a ⬝ᵥ (d.U j *ᵥ η) =
      r * (c.last ⬝ᵥ (d.U j *ᵥ η)) + s * (A.across η ⬝ᵥ (d.U j *ᵥ η)) := by
  obtain ⟨x,y,hh⟩ := V.affine_height ht H E a b hs
  refine ⟨x,y/V.δ η,?_⟩
  intro j hj
  have he := V.mixed_ratio η ht j hj.1
  have hδ := V.nz η ht
  have h0 := V.good η ht j hj.2.2.2
  have hb := hh j hj
  unfold heightValue param at hb
  have hv : A.offset j η = V.δ η * (F.Y (A.observed j) / F.X (A.observed j)) * A.primary j η := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hj.2.1,mul_comm]
    exact he
  change _ = x * A.primary j η + (y/V.δ η) * A.offset j η
  rw [hv,(div_eq_iff h0).mp hb]
  field_simp
  <;> ring

theorem trace_affine (ht : V.P η) (H : Data d c e ξ i η) (E : Relations A H)
    (a b : K) (hs : H.secondAxis = a • F.z + b • A.x)
    (w : firstD (d.rescale H.u) η) :
    let C := sliceMap (d.rescale H.u) η w
    ∃ r s : K, ∀ j, F.InMix j → trace (d.W j * C H.a) =
      r * trace (d.W j * C c.last) + s * trace (d.W j * C (A.across η)) := by
  intro C
  obtain ⟨r,s,he⟩ := V.affine_read ht H E a b hs
  refine ⟨r,s,?_⟩
  intro j hj
  have hγ (u) : (H.u j : K) * trace (d.W j * C u) =
      (↑((H.u j)⁻¹) : K) * (u ⬝ᵥ (d.U j *ᵥ η)) * w.val j := by
    have hh := congrFun ((d.rescale H.u).gamma_conductorMatrix _ w (hyperplaneInput η u)) j
    rw [Pi.mul_apply,Coefficients.alpha_hyperplaneInput_apply] at hh
    change trace (((H.u j : K) • d.W j) * C u) =
      (u ⬝ᵥ (((↑((H.u j)⁻¹) : K) • d.U j) *ᵥ η)) * w.val j at hh
    rwa [Matrix.smul_mul,trace_smul,smul_mulVec,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  apply mul_left_cancel₀ (Units.ne_zero (H.u j))
  rw [hγ,mul_add,mul_left_comm (H.u j : K) r,mul_left_comm (H.u j : K) s,hγ,hγ,he j hj]
  ring

#print axioms affine_read
#print axioms trace_affine
end Variation
end Plane
end Axes
end R21.Solo
