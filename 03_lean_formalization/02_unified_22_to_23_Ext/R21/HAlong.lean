import R21.HCoordinates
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

noncomputable def along (A : Axes d c e ξ i) (j : Fin 21) : MvPolynomial (Fin 3) K :=
  poly (readForm (d.U ξ) A.n) * poly (readForm (d.U j) A.m) -
    poly (readForm (d.U ξ) A.m) * poly (readForm (d.U j) A.n)

noncomputable def cleared (A : Axes d c e ξ i) (j : Fin 21) :=
  poly (A.primary i) * A.along j - A.along i * poly (A.primary j)

theorem along_eval (A : Axes d c e ξ i) (t : ProfileCol K) (j : Fin 21) :
    eval t (A.along j) = A.side t ⬝ᵥ (d.U j *ᵥ t) := by
  rw [along,map_sub,map_mul,map_mul,poly_eval,poly_eval,poly_eval,poly_eval,
    side,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  rfl

theorem cleared_eval (A : Axes d c e ξ i) (t : ProfileCol K) (j : Fin 21) :
    eval t (A.cleared j) =
      A.primary i t * (A.side t ⬝ᵥ (d.U j *ᵥ t)) -
        (A.side t ⬝ᵥ (d.U i *ᵥ t)) * A.primary j t := by
  rw [cleared,map_sub,map_mul,map_mul,poly_eval,poly_eval,along_eval,along_eval]

theorem clear_offset (A : Axes d c e ξ i) (t : ProfileCol K) (j : Fin 21) (hg : A.Good t) :
    eval t (A.cleared j) = A.primary i t * A.offset j t := by
  have hn : c.last ⬝ᵥ (d.U i *ᵥ t) ≠ 0 := hg.2.2.1 i A.hi
  rw [cleared_eval,offset,across,slope,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  change (c.last ⬝ᵥ (d.U i *ᵥ t)) * _ - _ * (c.last ⬝ᵥ (d.U j *ᵥ t)) =
    (c.last ⬝ᵥ (d.U i *ᵥ t)) * _
  field_simp

namespace Plane
variable (F : Plane A)
noncomputable def firstFactor (j : Fin 21) : Form K :=
  F.X (A.observed j) • F.Z - F.Z (A.observed j) • F.X
noncomputable def lastFactor (j : Fin 21) : Form K :=
  F.Y (A.observed j) • F.Z - F.Z (A.observed j) • F.Y

theorem along_pair {p : MvPolynomial (Fin 3) K} (hd : R21.Joint.Dense (F.At p))
    (j k : Fin 21) (t : ProfileCol K) :
    eval t (A.cleared j) * F.firstFactor j t * A.primary k t * F.lastFactor k t =
    eval t (A.cleared k) * F.firstFactor k t * A.primary j t * F.lastFactor j t := by
  let M := fun j k => A.cleared j * poly (F.firstFactor j) * poly (A.primary k) * poly (F.lastFactor k)
  have hm (j k) (t) : eval t (M j k) = eval t (A.cleared j) * F.firstFactor j t *
      A.primary k t * F.lastFactor k t := by simp only [M,map_mul,poly_eval]
  have h0 : M j k - M k j = 0 := by
    apply dense_poly hd
    intro u hu
    obtain ⟨_,hg,_,H,E,_,_,_,he⟩ := hu
    have hx (r) : A.offset r u * F.firstFactor r u =
        E.delta F.B * A.primary r u * F.lastFactor r u := by
      simp only [firstFactor,lastFactor,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      exact he r
    rw [map_sub,hm,hm,clear_offset _ _ _ hg,clear_offset _ _ _ hg,
      mul_assoc (A.primary i u) (A.offset j u),mul_assoc (A.primary i u) (A.offset k u),hx,hx]
    ring
  rw [← hm,← hm,sub_eq_zero.mp h0]

theorem on_flat {p : MvPolynomial (Fin 3) K} (hd : R21.Joint.Dense (F.At p))
    (j k : Fin 21) (hj : F.Z (A.observed j) ≠ 0) (hk : F.Z (A.observed k) ≠ 0)
    (t : ProfileCol K) (ht : F.Z t = 0) (hx : F.X t ≠ 0) (hy : F.Y t ≠ 0) :
    eval t (A.cleared j) * A.primary k t = eval t (A.cleared k) * A.primary j t := by
  have hh := F.along_pair hd j k t
  simp only [firstFactor,lastFactor,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,ht,mul_zero,zero_sub] at hh
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hj hk) (mul_ne_zero hx hy))
  linear_combination hh

#print axioms along_pair
#print axioms on_flat
end Plane
end Axes
end R21.Solo
