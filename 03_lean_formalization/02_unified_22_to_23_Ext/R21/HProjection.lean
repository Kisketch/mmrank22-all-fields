import R21.HClear
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable (A : Axes d c e ξ i) (H : Data d c e ξ i η)

def Projection (A : Axes d c e ξ i) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ (k : Fin 21) (z : ProfileCol K), (k = A.r ∨ k = A.t) ∧
    LinearIndependent K ![c.first,d.V k *ᵥ A.x] ∧
    d.V i *ᵥ z = 0 ∧ d.V A.j *ᵥ z ≠ 0 ∧ d.V A.k *ᵥ z ≠ 0 ∧
    R21.Joint.Dense (fun t => OpenAt p t ∧ A.Good t ∧
      ∃ (H : Data d c e ξ i t) (E : Relations A H),
        E.R ⬝ᵥ (d.V k *ᵥ A.x) = 0 ∧ E.R ⬝ᵥ c.first ≠ 0 ∧
        ∃ r s : K, r ≠ 0 ∧ s ≠ 0 ∧ H.secondAxis = r • z + s • A.x)

theorem constant_projection [IsAlgClosed K] {p : MvPolynomial (Fin 3) K}
    (hd : R21.Joint.Dense (A.Available p)) : A.Projection p := by
  obtain ⟨j,k,ho,hk,q,he,hD⟩ := A.ordered hd
  obtain ⟨t,_,⟨_,hg,_,H,hE⟩,ha⟩ := hD 1 one_ne_zero
  obtain ⟨E⟩ := hE
  obtain ⟨_,_,_,hr⟩ := A.order H E ho
  obtain ⟨z,⟨r,_,hr'⟩,hz,hj,hk'⟩ := A.line_clear H hg
  have hM : (d.V j - q • d.V k) *ᵥ z = 0 := by
    have h0 : (d.V j - q • d.V k) *ᵥ A.x = 0 := by rw [sub_mulVec,smul_mulVec,he,sub_self]
    rw [hr',mulVec_sub,mulVec_smul,h0,smul_zero,sub_zero]
    exact (A.fixed_solutions H hg E ho q he ha).1
  have hor : k = A.r ∨ k = A.t := ho.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  refine ⟨k,z,hor,E.independent_ray hg hk hr,hz,hj,hk',?_⟩
  intro g hq
  obtain ⟨v,hv,⟨hp,hg',_,H',hE'⟩,ha'⟩ := hD g hq
  obtain ⟨E'⟩ := hE'
  have hsol := (A.fixed_solutions H' hg' E' ho q he ha').2 z hM
  refine ⟨v,hv,hp,hg',H',E',?_,E'.rp_ne hg',A.plane_constants H' hg' hz hj hsol⟩
  obtain ⟨s,hs,hx⟩ := H'.x_fixed A.x A.hx A.hW
  have hh := (A.order H' E' ho).2.2.2
  rw [hx,mulVec_smul,dotProduct_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hs

theorem from_solo [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ : Fin 21) (hs : SoloCase d c ξ p) :
    ∃ (i : Fin 21) (A : Axes d c e ξ i), A.Projection p := by
  obtain ⟨i,A,hD⟩ := available hr ho hd c e ξ hs
  exact ⟨i,A,A.constant_projection hD⟩

#print axioms constant_projection
#print axioms from_solo
end Axes
end R21.Solo
