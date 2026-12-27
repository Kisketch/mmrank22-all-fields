import R21.GDApply
import R21.TOffAnchor

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j k t : Fin 21}
variable {e : PhysicalAtom d.rotate.rotate} {l : ProfileCol K}

theorem relink (o : Column d c ξ i j η) (r : ProfileCol K) (q : K) (hq : q ≠ 0)
    (h : o.Linked e t (q • r)) : o.Linked e t r := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,z,hz,he⟩ := h
  rw [smul_dotProduct,smul_eq_mul] at h7 h8 h9
  rw [mulVec_smul] at he
  refine ⟨h1,h2,h3,h4,h5,h6,(mul_eq_zero.mp h7).resolve_left hq,
    (mul_eq_zero.mp h8).resolve_left hq,(mul_eq_zero.mp h9).resolve_left hq,
    q⁻¹*z,mul_ne_zero (inv_ne_zero hq) hz,?_⟩
  rw [← smul_smul,← he,inv_smul_smul₀ hq]

def LinkedAt (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i j t : Fin 21) (l η : ProfileCol K) : Prop :=
  MatrixDirectionGeneric d.U η ∧ ∃ o : Column d c ξ i j η, o.Linked e t l

theorem dense_link [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hd : d ∈ orbit a)
    (hk : k ∈ c.support) (he : k ∈ e.support)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hne : i ≠ j)
    (h : R21.Joint.Dense (fun η => OpenAt p η ∧ DoubleAt d c ξ i j η)) :
    ∃ t G l, t ≠ k ∧ Identifies d e t G l ∧ R21.Joint.Dense (LinkedAt d c e ξ i j t l) := by
  let F := fun z : Fin 21 × Set (Fin 21) => fun η =>
    z.1 ≠ k ∧ ∃ l, Identifies d e z.1 z.2 l ∧ LinkedAt d c e ξ i j z.1 l η
  obtain ⟨s,hs,hdir⟩ := direction_open d
  have hF : R21.Joint.Dense (fun η => ∃ z, F z η) := by
    intro q hq
    obtain ⟨η,hη,hp,hD⟩ := h (q*s) (mul_ne_zero hq hs)
    unfold OpenAt at hη
    rw [map_mul] at hη
    obtain ⟨hn,hg⟩ := hr.2.1 η hp
    obtain ⟨o⟩ := make_column hn (hg d hd).1.1.1 c ξ i j hi hj hne hD
    obtain ⟨t,G,l,ht,hid,ho⟩ := o.identify e hk he
    exact ⟨η,left_ne_zero_of_mul hη,(t,G),ht,l,hid,hdir η (right_ne_zero_of_mul hη),o,ho⟩
  obtain ⟨⟨t,G⟩,hh⟩ := dense_finite (P := F) hF
  obtain ⟨_,_,ht,r,hr',_⟩ := hh 1 one_ne_zero
  refine ⟨t,G,r,ht,hr',?_⟩
  intro q hq
  obtain ⟨η,hη,_,l,hl,hdir',o,ho⟩ := hh q hq
  obtain ⟨z,hz⟩ := hr'.2.2 l hl.2.1
  have hz0 : z ≠ 0 := fun h0 => hl.1 (by rw [hz,h0,zero_smul])
  rw [hz] at ho
  exact ⟨η,hη,hdir',o,relink o r z hz0 ho⟩

theorem link_plane (hl : l ≠ 0) (hξ : 2 ≤ (d.U ξ).rank)
    (h : R21.Joint.Dense (LinkedAt d c e ξ i j t l)) :
    l ᵥ* d.U ξ = 0 ∧ l ᵥ* d.U i = 0 ∧ l ᵥ* d.U j = 0 ∧
    (d.U ξ).mulVecLin.range = coordinateHyperplane l := by
  have hy := dense_annihilate (d.U ξ) l (by
    intro q hq
    obtain ⟨η,hη,_,o,_,_,_,_,_,_,hly,_⟩ := h q hq
    obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp o.hY
    exact ⟨η,hη,by dsimp only; rw [← hm,dotProduct_smul,hly,smul_zero]⟩)
  refine ⟨hy,dense_annihilate _ _ ?_,dense_annihilate _ _ ?_,?_⟩
  · intro q hq
    obtain ⟨η,hη,_,o,_,_,_,_,_,_,_,hi,_⟩ := h q hq
    exact ⟨η,hη,(o.from_normal l i).mp hi⟩
  · intro q hq
    obtain ⟨η,hη,_,o,_,_,_,_,_,_,_,_,hj,_⟩ := h q hq
    exact ⟨η,hη,(o.from_normal l j).mp hj⟩
  obtain ⟨hs,hr⟩ := plane_of_row _ _ hl hy
  apply Submodule.eq_of_le_of_finrank_eq hs
  rw [Matrix.finrank_range_mulVecLin]
  have hh := finrank_coordinateHyperplane_add_one l hl
  rw [Fintype.card_fin] at hh
  omega

end R21.GD

