import R21.PairCase
import R21.TMovingPlane
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint R21.Pole
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def PlaneCase (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  AnchorCase a p ∧ ∀ d ∈ orbit a, ∀ (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate),
    ∃ i z, R21.Joint.Dense (fun ξ => OpenAt p ξ ∧ PivotAt d c i z ξ) ∧
      ((d.U i).rank ≤ 1 ∨ (2 ≤ (d.U i).rank ∧
        (z = false ∨ ∃ j k, (∀ b : PhysicalAtom d, k ∈ b.support) ∧ MovingPlane d c e p i j k)))

theorem plane_case [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : AnchorCase a p) : PlaneCase a p := by
  refine ⟨h,?_⟩
  intro d hd c e
  obtain ⟨i,z,hh,hs⟩ := h.2 d hd c
  refine ⟨i,z,hh,?_⟩
  rcases hs with hl|⟨hi,hz|⟨j,k,hk,hD⟩⟩
  · exact Or.inl hl
  · exact Or.inr ⟨hi,Or.inl hz⟩
  exact Or.inr ⟨hi,Or.inr ⟨j,k,hk,moving_plane hr hd c e i j k hi hk hD⟩⟩

theorem plane_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, PairCase d p) ∨ PlaneCase a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  refine ⟨p,hp,?_⟩
  rcases refined_split a p hp with ⟨d,hd,hW⟩|hT
  · exact Or.inl ⟨d,hd,pair_case d p hW⟩
  exact Or.inr (plane_case hp hT)

#print axioms plane_case
#print axioms plane_fields
end R21.Route
