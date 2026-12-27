import R21.TOpenFields
import R21.TPivotAnchor
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def OffAnchor (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  FixedOrOpen a p ∧ ∀ d ∈ orbit a, ∀ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate),
    ∃ i z, R21.Joint.Dense (fun ξ => OpenAt p ξ ∧ PivotAt d c i z ξ) ∧
      ((d.U i).rank ≤ 1 ∨ (2 ≤ (d.U i).rank ∧ z = false ∧
        i ∉ b.support ∧ i ∉ c.support ∧ i ∉ e.support))

theorem off_anchor [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : FixedOrOpen a p) : OffAnchor a p := by
  refine ⟨h,?_⟩
  intro d hd b c e
  obtain ⟨i,z,hg,hi⟩ := h.2 d hd c
  refine ⟨i,z,hg,?_⟩
  rcases hi with hl|⟨h2,rfl⟩
  · exact Or.inl hl
  refine Or.inr ⟨h2,rfl,?_,?_,?_⟩
  · intro hb
    exact (by omega : ¬ (d.U i).rank ≤ 1) (b.ranks_eq_one hb).1.le
  · intro hc
    apply (by omega : ¬ (d.U i).rank ≤ 1)
    apply Pole.pivot_on_anchor c e i hc
    intro q hq
    obtain ⟨ξ,hξ,hp,ht⟩ := hg q hq
    obtain ⟨hn,ha⟩ := hr.2.1 ξ hp
    exact ⟨ξ,hξ,hn,(ha d hd).1.1.1,ht⟩
  intro he
  exact (by omega : ¬ (d.U i).rank ≤ 1) (e.ranks_eq_one he).2.le

theorem outside_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧
      ((∃ d ∈ orbit a, HighCase d p ∧ ¬ NoHighOnOpen d) ∨ OffAnchor a p) := by
  obtain ⟨p,hp,hh⟩ := open_fields K U V W h
  exact ⟨p,hp,hh.imp_right (off_anchor hp)⟩

#print axioms off_anchor
#print axioms outside_fields
end R21.Route
