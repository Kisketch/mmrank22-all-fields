import R21.HNoMixed
import R21.LastFields
set_option autoImplicit false
set_option maxHeartbeats 820000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Joint R21.Solo
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def Unmixed (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ d ∈ orbit a, ∃ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21), 2 ≤ (d.U ξ).rank ∧
      ξ ∉ b.support ∧ ξ ∉ c.support ∧ ξ ∉ e.support ∧ SoloCase d c ξ p ∧
      ∃ (i : Fin 21) (A : Axes d c e ξ i) (F : Axes.Plane A), A.Projection p ∧
        R21.Joint.Dense (F.At p) ∧ ¬ F.Mixed ∧ F.Repeated p

theorem unmixed [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) : OffAnchor a p ∧ (Unmixed a p ∨ FixedDirections a p) := by
  obtain ⟨ho,hh⟩ := last_cases hr
  refine ⟨ho,hh.imp_left ?_⟩
  rintro ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,i,A,F,hp,hD,_,hm⟩
  exact ⟨d,hd,b,c,e,ξ,hξ,hb,hc,he,hs,i,A,F,hp,hD,hm.resolve_left (F.no_mixed hD)⟩

theorem unmixed_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      (Unmixed a p ∨ FixedDirections a p) := by
  intro a
  obtain ⟨p,hp⟩ := prepared_open a
  exact ⟨p,hp,unmixed hp⟩

#print axioms unmixed
#print axioms unmixed_fields
end R21.Route
