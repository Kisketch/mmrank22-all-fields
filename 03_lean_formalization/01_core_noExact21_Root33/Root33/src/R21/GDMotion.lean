import R21.GDJ

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

structure Chart (A : Coords d c e ξ i j) where
  x : ProfileCol K
  Z : ProfileCol K
  hx : x ≠ 0
  zx : A.z ⬝ᵥ x = 0
  nx : A.n ⬝ᵥ x = 0
  zz : A.z ⬝ᵥ Z = 0
  nz : A.n ⬝ᵥ Z = 1

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

theorem along (v : ProfileCol K) (hz : A.z ⬝ᵥ v = 0) (hn : A.n ⬝ᵥ v = 0) :
    ∃ a : K, v = a • C.x := by
  exact two_q_annihilators_detect_line _ _ _ _ C.hx (by rw [dotProduct_comm];exact C.zx)
    (by rw [dotProduct_comm];exact C.nx) A.rows (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])

noncomputable def W (η : ProfileCol K) := (A.L η + A.N η) • C.Z - A.N η • e.first

theorem motion (o : Column d c ξ i j η) (ho : o.Linked e A.t A.l) :
    ∃ u q v : K, u ≠ 0 ∧ q ≠ 0 ∧ o.x = u • C.x ∧ o.J.val *ᵥ A.l = q • e.first ∧
      o.J.val *ᵥ A.B η = q • C.W η + v • C.x := by
  obtain ⟨hz,hn,_,_,q,hq,hJl,hzg,hzs,hng,hns⟩ := A.act o ho
  obtain ⟨u,hu⟩ := C.along _ hz hn
  have hu0 : u ≠ 0 := fun h => o.xn (by rw [hu,h,zero_smul])
  have hzT : A.z ⬝ᵥ e.first = 1 := testRow_one A.he
  have hnT : A.n ⬝ᵥ e.first = 1 := testRow_one A.ht
  have h1 : A.z ⬝ᵥ (o.J.val *ᵥ A.B η - q • C.W η) = 0 := by
    simp only [B,W,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,
      hzg,hzs,hzT,C.zz,smul_eq_mul]
    ring
  have h2 : A.n ⬝ᵥ (o.J.val *ᵥ A.B η - q • C.W η) = 0 := by
    simp only [B,W,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,
      hng,hns,hnT,C.nz,smul_eq_mul]
    ring
  obtain ⟨v,hv⟩ := C.along _ h1 h2
  exact ⟨u,q,v,hu0,hq,hu,hJl,by rw [← hv,add_comm,sub_add_cancel]⟩

noncomputable abbrev V (m : Fin 21) := d.V m *ᵥ C.x
noncomputable abbrev T (_C : Chart A) (m : Fin 21) := d.V m *ᵥ e.first
noncomputable abbrev E (_C : Chart A) (m : Fin 21) := readForm (d.U m) A.l
noncomputable def M (_C : Chart A) (m : Fin 21) (η : ProfileCol K) := A.B η ⬝ᵥ (d.U m *ᵥ η)
end Chart
end Coords
end R21.GD

