import R21.HFrozen
import R21.GDTwoEq
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
theorem two_equations [IsAlgClosed K] : TwoEquations K := by
  intro d η hn hg
  exact GD.two_equations hn hg

namespace Axes
variable (A : Axes d c e ξ i) (H : Data d c e ξ i η)

theorem actual_relations [IsAlgClosed K] (hg : A.Good η) :
    Nonempty (Relations A H) := A.relations H two_equations hg

def Available (A : Axes d c e ξ i) (p : MvPolynomial (Fin 3) K) (η : ProfileCol K) : Prop :=
  OpenAt p η ∧ A.Good η ∧ A.Safe η ∧ ∃ H : Data d c e ξ i η, Nonempty (Relations A H)

theorem available [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ : Fin 21) (hs : SoloCase d c ξ p) :
    ∃ (i : Fin 21) (A : Axes d c e ξ i), R21.Joint.Dense (A.Available p) := by
  obtain ⟨i,A,h⟩ := axes_dense hr ho hd c e ξ hs
  refine ⟨i,A,?_⟩
  intro q hq
  obtain ⟨t,ht,⟨⟨hp,hH⟩,hg⟩,hS⟩ := A.safe_dense h q hq
  obtain ⟨H⟩ := hH
  exact ⟨t,ht,hp,hg,hS,H,A.actual_relations H hg⟩

theorem ordered [IsAlgClosed K] {p : MvPolynomial (Fin 3) K}
    (hd : R21.Joint.Dense (A.Available p)) :
    ∃ j k : Fin 21, (j = A.r ∧ k = A.t ∨ j = A.t ∧ k = A.r) ∧
      d.V k *ᵥ A.x ≠ 0 ∧ ∃ q : K, d.V j *ᵥ A.x = q • (d.V k *ᵥ A.x) ∧
      R21.Joint.Dense (fun t => A.Available p t ∧ Avoids t (d.V j - q • d.V k)) := by
  obtain ⟨t,_,_,hg,hs,H,hE⟩ := hd 1 one_ne_zero
  obtain ⟨E⟩ := hE
  obtain ⟨j,k,ho,hk,q,he⟩ := A.fixed_kernel H hg hs E
  have hx : (d.V j - q • d.V k) *ᵥ A.x = 0 := by rw [sub_mulVec,smul_mulVec,he,sub_self]
  exact ⟨j,k,ho,hk,q,he,add_open hd (matrix_avoid _ A.x A.hx hx)⟩

#print axioms R21.Solo.two_equations
#print axioms actual_relations
#print axioms available
#print axioms ordered
end Axes
end R21.Solo
