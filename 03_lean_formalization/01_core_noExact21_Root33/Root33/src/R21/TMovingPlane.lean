import R21.TDenseAlignment
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem plane_of_row (U : Mat K) (l : ProfileCol K) (hl : l ≠ 0)
    (h : l ᵥ* U = 0) : U.mulVecLin.range ≤ coordinateHyperplane l ∧ U.rank ≤ 2 := by
  have hle : U.mulVecLin.range ≤ coordinateHyperplane l := by
    rintro _ ⟨x,rfl⟩
    change l ⬝ᵥ (U *ᵥ x) = 0
    rw [dotProduct_mulVec,h,zero_dotProduct]
  have hd := finrank_coordinateHyperplane_add_one l hl
  rw [Fintype.card_fin] at hd
  have hh := Submodule.finrank_mono hle
  rw [Matrix.finrank_range_mulVecLin] at hh
  exact ⟨hle,by omega⟩

def MovingPlane (d : Alg21 K) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (p : MvPolynomial (Fin 3) K) (i j k : Fin 21) : Prop :=
  ∃ t G l, Identifies d e t G l ∧ l ᵥ* d.U i = 0 ∧ l ᵥ* d.U j = 0 ∧
    (d.U i).rank = 2 ∧ (d.U i).mulVecLin.range = coordinateHyperplane l ∧
    (d.U j).mulVecLin.range ≤ (d.U i).mulVecLin.range ∧ (d.U j).rank ≤ 2 ∧
    R21.Joint.Dense (fun ξ => OpenAt p ξ ∧ SingleZero c i j k ξ ∧ Aligned d c e i j k t l ξ)

theorem moving_plane [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (h : Remaining a p) (hd : d ∈ orbit a) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (i j k : Fin 21) (hr : 2 ≤ (d.U i).rank)
    (hk : ∀ b : PhysicalAtom d, k ∈ b.support)
    (hs : R21.Joint.Dense (fun ξ => OpenAt p ξ ∧ SingleZero c i j k ξ)) :
    MovingPlane d c e p i j k := by
  obtain ⟨t,G,l,hid,hm⟩ := dense_alignment c e i j k hk (OpenAt p) (by
    intro q hq
    obtain ⟨ξ,hq',hp,hξ⟩ := hs q hq
    obtain ⟨hn,hg⟩ := h.2.1 ξ hp
    exact ⟨ξ,hq',hp,hn,(hg d hd).1.1.1,hξ⟩)
  have hi := dense_annihilate (d.U i) l (by
    intro q hq
    obtain ⟨ξ,hq',_,_,_,_,_,hi,_⟩ := hm q hq
    exact ⟨ξ,hq',hi⟩)
  have hj := dense_annihilate (d.U j) l (by
    intro q hq
    obtain ⟨ξ,hq',_,_,_,_,_,_,hj,_⟩ := hm q hq
    exact ⟨ξ,hq',hj⟩)
  obtain ⟨hi',hi2⟩ := plane_of_row _ _ hid.1 hi
  obtain ⟨hj',hj2⟩ := plane_of_row _ _ hid.1 hj
  have he := Submodule.eq_of_le_of_finrank_eq hi' (by
    rw [Matrix.finrank_range_mulVecLin]
    have hh := finrank_coordinateHyperplane_add_one l hid.1
    rw [Fintype.card_fin] at hh
    omega)
  exact ⟨t,G,l,hid,hi,hj,le_antisymm hi2 hr,he,by rw [he];exact hj',hj2,hm⟩

#print axioms plane_of_row
#print axioms moving_plane
end R21.Pole
