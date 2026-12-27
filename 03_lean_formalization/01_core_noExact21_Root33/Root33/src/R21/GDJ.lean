import R21.GDLine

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

theorem row_action (o : Column d c ξ i j η) {m : Fin 21}
    (hm : m ∈ e.support) (ha : o.a ⬝ᵥ (d.U m *ᵥ η) = 0)
    {q : K} (hq : q ≠ 0) (hJl : o.J.val *ᵥ A.l = q • e.first)
    (w : ProfileCol K) :
    testRow e m ⬝ᵥ (o.J.val *ᵥ w) =
      (w ⬝ᵥ (d.U m *ᵥ c.first)) / (A.l ⬝ᵥ (d.U m *ᵥ c.first)) * q := by
  have hh := (o.unit_action hm ha q hq hJl).2.2 w
  have h0 : e.last ⬝ᵥ (d.V m *ᵥ e.first) ≠ 0 := (support_read (d := d.rotate) e m).mpr hm
  rw [testRow,smul_dotProduct,← dotProduct_mulVec,hh,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_left_comm,inv_mul_cancel₀ h0,mul_one]

theorem act (o : Column d c ξ i j η) (h : o.Linked e A.t A.l) :
    A.z ⬝ᵥ o.x = 0 ∧ A.n ⬝ᵥ o.x = 0 ∧ d.V A.k *ᵥ o.x = 0 ∧ d.V A.t *ᵥ o.x = 0 ∧
    ∃ q : K, q ≠ 0 ∧ o.J.val *ᵥ A.l = q • e.first ∧
      A.z ⬝ᵥ (o.J.val *ᵥ A.g) = 0 ∧ A.z ⬝ᵥ (o.J.val *ᵥ A.s) = q ∧
      A.n ⬝ᵥ (o.J.val *ᵥ A.g) = q ∧ A.n ⬝ᵥ (o.J.val *ᵥ A.s) = 0 := by
  obtain ⟨_,hat,_,_,_,_,_,_,_,q,hq,hJl⟩ := h
  have hk := o.common_zero A.hk A.he
  have ht := (o.from_normal _ _).mp hat
  have ok := o.dense_in _ _ hk hk
  have ot := o.dense_in _ _ ht ht
  refine ⟨?_,?_,ok,ot,q,hq,hJl,?_,?_,?_,?_⟩
  · rw [z,testRow,smul_dotProduct,← dotProduct_mulVec,Column.x,ok,dotProduct_zero,smul_zero]
  · rw [n,testRow,smul_dotProduct,← dotProduct_mulVec,Column.x,ot,dotProduct_zero,smul_zero]
  · rw [z,A.row_action o A.he hk hq hJl,A.hgk,zero_div,zero_mul]
  · rw [z,A.row_action o A.he hk hq hJl,A.hsk,div_self A.hlk,one_mul]
  · rw [n,A.row_action o A.ht ht hq hJl,A.hgt,div_self A.hlt,one_mul]
  · rw [n,A.row_action o A.ht ht hq hJl,A.st,zero_div,zero_mul]

theorem rows : LinearIndependent K ![A.z,A.n] := by
  obtain ⟨_,_,_,o,ho⟩ := A.hlink 1 one_ne_zero
  obtain ⟨_,_,_,_,q,hq,_,hz,_,hn,_⟩ := A.act o ho
  rw [linearIndependent_fin2]
  refine ⟨fun (h : A.n = 0) => hq (by rw [← hn,h,zero_dotProduct]),?_⟩
  intro a ha
  change a • A.n = A.z at ha
  rw [← ha,smul_dotProduct,hn,smul_eq_mul] at hz
  have hh : A.z ⬝ᵥ e.first = 1 := testRow_one A.he
  rw [← ha,(mul_eq_zero.mp hz).resolve_right hq,zero_smul,zero_dotProduct] at hh
  exact zero_ne_one hh

theorem axes :
    ∃ x Z : ProfileCol K, x ≠ 0 ∧ A.z ⬝ᵥ x = 0 ∧ A.n ⬝ᵥ x = 0 ∧
      A.z ⬝ᵥ Z = 0 ∧ A.n ⬝ᵥ Z = 1 := by
  obtain ⟨_,_,_,o,ho⟩ := A.hlink 1 one_ne_zero
  obtain ⟨hz,hn,_⟩ := A.act o ho
  obtain ⟨_,Z,_,_,h1,h2⟩ := two_independent_dual_rows _ _ A.rows
  exact ⟨o.x,Z,o.xn,hz,hn,by rwa [dotProduct_comm],by rwa [dotProduct_comm]⟩

end Coords
end R21.GD

