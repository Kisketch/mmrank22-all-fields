import R21.TReadSplit
set_option autoImplicit false
set_option maxHeartbeats 820000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint R21.Pole
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

def FixedDirections (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∀ d ∈ orbit a, ∀ c : PhysicalAtom d.rotate,
    ∃ i z, R21.Joint.Dense (fun ξ => OpenAt p ξ ∧ PivotAt d c i z ξ) ∧ (d.U i).rank ≤ 1

def MovingReads (a : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (H : ∀ d : Alg21 K, PhysicalAtom d.rotate → Fin 21 → MvPolynomial (Fin 3) K → Prop) : Prop :=
  ∃ d ∈ orbit a, ∃ (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21), 2 ≤ (d.U ξ).rank ∧
      ξ ∉ b.support ∧ ξ ∉ c.support ∧ ξ ∉ e.support ∧ H d c ξ p

theorem reads_split [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : OffAnchor a p) :
    MovingReads a p DoubleCase ∨ MovingReads a p SoloCase ∨ FixedDirections a p := by
  by_cases hD : MovingReads a p DoubleCase
  · exact Or.inl hD
  by_cases hS : MovingReads a p SoloCase
  · exact Or.inr (Or.inl hS)
  right;right
  intro d hd c
  obtain ⟨i,z,hg,_⟩ := h.1.2 d hd c
  obtain ⟨η,_,hp,_⟩ := hg 1 one_ne_zero
  have hj := (h.1.1.1.1.1 η hp).1.1
  obtain ⟨b⟩ := (hj d hd).2
  obtain ⟨e⟩ := (hj _ (cycle_mem (cycle_mem hd))).2
  obtain ⟨ξ,t,ht,hξ⟩ := h.2 d hd b c e
  rcases hξ with hl|⟨hrk,rfl,hb,hc,he⟩
  · exact ⟨ξ,t,ht,hl⟩
  rcases split_reads hr hd c e ξ hrk ht with h1|h1
  · exact (hD ⟨d,hd,b,c,e,ξ,hrk,hb,hc,he,h1⟩).elim
  exact (hS ⟨d,hd,b,c,e,ξ,hrk,hb,hc,he,h1⟩).elim

theorem reads_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    let a := (show Exact21 U V W from h).asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), Remaining a p ∧ OffAnchor a p ∧
      (MovingReads a p DoubleCase ∨ MovingReads a p SoloCase ∨ FixedDirections a p) := by
  obtain ⟨p,hp,ho,_⟩ := only_241_fields K U V W h
  exact ⟨p,hp,ho,reads_split hp ho⟩

#print axioms reads_split
#print axioms reads_fields
end R21.Route
