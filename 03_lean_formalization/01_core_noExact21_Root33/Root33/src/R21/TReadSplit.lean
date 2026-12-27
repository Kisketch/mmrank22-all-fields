import R21.Only241
import R21.TSoloPlane
import R21.GDBase
set_option autoImplicit false
set_option maxHeartbeats 820000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint R21.Pole
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K] {d : Alg21 K}

def DoubleCase (d : Alg21 K) (c : PhysicalAtom d.rotate) (ξ : Fin 21)
    (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ i ∈ c.support, ∃ j ∈ c.support, i ≠ j ∧
    R21.Joint.Dense (fun η => OpenAt p η ∧ GD.DoubleAt d c ξ i j η)

def SoloCase (d : Alg21 K) (c : PhysicalAtom d.rotate) (ξ : Fin 21)
    (p : MvPolynomial (Fin 3) K) : Prop :=
  c.last ᵥ* d.U ξ = 0 ∧ (d.U ξ).rank = 2 ∧ (d.U ξ).mulVecLin.range = coordinateHyperplane c.last ∧
    ∃ i ∈ c.support, R21.Joint.Dense (fun η => OpenAt p η ∧ SoloAt d c ξ i η)

theorem split_reads [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hd : d ∈ orbit a) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21) (hξ : 2 ≤ (d.U ξ).rank)
    (hh : R21.Joint.Dense (fun η => OpenAt p η ∧ PivotAt d c ξ false η)) :
    DoubleCase d c ξ p ∨ SoloCase d c ξ p := by
  let F := fun z : Fin 21 × Fin 21 => fun η =>
    OpenAt p η ∧ z.1 ∈ c.support ∧ z.2 ∈ c.support ∧ z.1 ≠ z.2 ∧ GD.DoubleAt d c ξ z.1 z.2 η
  let G := fun i : Fin 21 => fun η => OpenAt p η ∧ i ∈ c.support ∧ SoloAt d c ξ i η
  have h : R21.Joint.Dense (fun η => (∃ z, F z η) ∨ ∃ i, G i η) := by
    intro q hq
    obtain ⟨η,hη,hp,u,J,a,y,l,f,hs,hne,hiy,hl⟩ := hh q hq
    simp only [Bool.false_eq_true,if_false] at hl
    have hx : J.val *ᵥ a ≠ 0 := by
      obtain ⟨_,_,_,_,_,_,_,ha,_⟩ := hs
      exact fun h0 => ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (h0.trans (mulVec_zero _).symm))
    obtain ⟨i,hi,hvi⟩ := sees d c _ hx
    refine ⟨η,hη,?_⟩
    by_cases h0 : ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0
    · exact Or.inr ⟨i,hp,hi,u,J,a,y,l,f,hs,hne,hiy,hl,hvi,h0⟩
    push Not at h0
    obtain ⟨j,hj,hji,hvj⟩ := h0
    exact Or.inl ⟨(i,j),hp,hi,hj,hji.symm,u,J,a,y,l,f,hs,hne,hiy,hl,hvi,hvj⟩
  rcases dense_or h with hF|hG
  · obtain ⟨⟨i,j⟩,hz⟩ := dense_finite (P := F) hF
    obtain ⟨_,_,_,hi,hj,hij,_⟩ := hz 1 one_ne_zero
    refine Or.inl ⟨i,hi,j,hj,hij,?_⟩
    intro q hq
    obtain ⟨η,hη,hp,_,_,_,hD⟩ := hz q hq
    exact ⟨η,hη,hp,hD⟩
  obtain ⟨i,hz⟩ := dense_finite (P := G) hG
  obtain ⟨_,_,_,hi,_⟩ := hz 1 one_ne_zero
  have h0 := solo_plane c e ξ i hi hξ (by
    intro q hq
    obtain ⟨η,hη,hp,_,hs⟩ := hz q hq
    obtain ⟨hn,hg⟩ := hr.2.1 η hp
    exact ⟨η,hη,hn,(hg d hd).1.1.1,hs⟩)
  obtain ⟨hle,h2⟩ := plane_of_row _ _ c.last_ne_zero h0
  have hd' := finrank_coordinateHyperplane_add_one _ c.last_ne_zero
  rw [Fintype.card_fin] at hd'
  have hdim : finrank K (coordinateHyperplane c.last) = 2 := Nat.add_right_cancel hd'
  refine Or.inr ⟨h0,le_antisymm h2 hξ,Submodule.eq_of_le_of_finrank_eq hle
    (by rw [Matrix.finrank_range_mulVecLin,hdim,le_antisymm h2 hξ]),i,hi,?_⟩
  intro q hq
  obtain ⟨η,hη,hp,_,hs⟩ := hz q hq
  exact ⟨η,hη,hp,hs⟩

#print axioms split_reads
end R21.Route
