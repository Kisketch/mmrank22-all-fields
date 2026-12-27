import R21.TZeroTop
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def RaisedSolo (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i : Fin 21) (η : ProfileCol K) : Prop :=
  ∃ u J a y h f, StableInput d η u J a y h f ∧
    d.U ξ *ᵥ η ≠ 0 ∧ d.U ξ *ᵥ η ∈ Submodule.span K {y} ∧ h ⬝ᵥ c.first ≠ 0 ∧
    d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧
    (∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0) ∧
    y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) ≠ 0

theorem raise_solo [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i : Fin 21) (hplane : (d.U ξ).mulVecLin.range = coordinateHyperplane c.last)
    (hs : R21.Joint.Dense (fun η => OpenAt p η ∧ SoloAt d c ξ i η)) :
    R21.Joint.Dense (fun η => OpenAt p η ∧ RaisedSolo d c e ξ i η) := by
  let F := fun z : Fin 21 × Set (Fin 21) => fun η =>
    ∃ l, Identifies d e z.1 z.2 l ∧ l ⬝ᵥ (d.U ξ *ᵥ η) = 0 ∧
      ∃ m : ProfileCol K, c.last ⬝ᵥ m = 0 ∧ l ⬝ᵥ m ≠ 0
  have h : R21.Joint.Dense (fun η =>
      (OpenAt p η ∧ RaisedSolo d c e ξ i η) ∨ ∃ z, F z η) := by
    intro q hq
    obtain ⟨η,hη,hp,u,J,r,y,h,f,hI,hne,hiy,h0,hv,hkill⟩ := hs q hq
    refine ⟨η,hη,?_⟩
    by_cases hz : y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) = 0
    · obtain ⟨hn,hg⟩ := hr.2.1 η hp
      obtain ⟨t,G,l,hl⟩ := zero_top_identified hn (hg d hd).1.1.1 c e ξ u J r y h f hI hiy hz
      exact Or.inr ⟨(t,G),l,hl⟩
    exact Or.inl ⟨hp,u,J,r,y,h,f,hI,hne,hiy,h0,hv,hkill,hz⟩
  rcases dense_or h with hh|hf
  · exact hh
  obtain ⟨z,hz⟩ := dense_finite (P := F) hf
  obtain ⟨_,_,r,hr',_,m,hm,hne⟩ := hz 1 one_ne_zero
  have hkill : r ᵥ* d.U ξ = 0 := by
    apply dense_annihilate
    intro q hq
    obtain ⟨t,ht,l,hl,hh,_⟩ := hz q hq
    obtain ⟨c,hc⟩ := hr'.2.2 l hl.2.1
    have hc0 : c ≠ 0 := fun h => hl.1 (by rw [hc,h,zero_smul])
    rw [hc,smul_dotProduct,smul_eq_mul] at hh
    exact ⟨t,ht,(mul_eq_zero.mp hh).resolve_left hc0⟩
  have hrm : m ∈ (d.U ξ).mulVecLin.range := by rw [hplane];exact hm
  obtain ⟨v,rfl⟩ := hrm
  exact (hne (by change r ⬝ᵥ (d.U ξ *ᵥ v) = 0;rw [dotProduct_mulVec,hkill,zero_dotProduct])).elim

#print axioms raise_solo
end R21.Pole
