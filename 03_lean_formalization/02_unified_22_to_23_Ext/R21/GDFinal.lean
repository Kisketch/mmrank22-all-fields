import R21.GDVisible
import R21.GDBlind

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

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

variable [IsAlgClosed K]

theorem on_anchor (o : Column d c ξ i j η) (ho : o.Linked e A.t A.l)
    (v g : ProfileCol K) (ht : g ⬝ᵥ e.first = 0) (m : Fin 21) (hm : m ∈ c.support)
    (hv : C.V m = 0) : trace (d.W m * vecMulVec v g) = 0 := by
  obtain ⟨u,_,_,_,_,hx,_⟩ := C.motion o ho
  have hz : d.V m *ᵥ o.x = 0 := by
    rw [hx,mulVec_smul,show d.V m *ᵥ C.x = 0 from hv,smul_zero]
  have hmi : m ≠ i := by intro h;rw [h] at hz;exact o.hxi hz
  have hmj : m ≠ j := by intro h;rw [h] at hz;exact o.hxj hz
  have hik : i ≠ A.k := fun h => o.hxi (by
    change d.V i *ᵥ o.x = 0
    rw [show d.V i = d.V A.k from congrArg d.V h]
    exact (A.act o ho).2.2.1)
  have hjk : j ≠ A.k := fun h => o.hxj (by
    change d.V j *ᵥ o.x = 0
    rw [show d.V j = d.V A.k from congrArg d.V h]
    exact (A.act o ho).2.2.1)
  have hmk := three_support c o.hi o.hj A.hk o.hij hik hjk m hm hmi hmj
  obtain ⟨w,hw⟩ := e.U_mem A.he
  change vecMulVec e.first w = d.W A.k at hw
  rw [hmk,← hw,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,dotProduct_comm e.first,ht,smul_zero]

theorem finish {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n) (he : b.param m ≠ b.param n) :
    False := by
  obtain ⟨η,_,⟨o⟩,ha⟩ := avoid_all C.dense C.trap 1 one_ne_zero
  let g := A.z - A.n
  have hx : g ⬝ᵥ C.x = 0 := by unfold g;rw [sub_dotProduct,C.zx,C.nx,sub_zero]
  have ht : g ⬝ᵥ e.first = 0 := by
    unfold g
    rw [sub_dotProduct,show A.z ⬝ᵥ e.first = 1 from testRow_one A.he,
      show A.n ⬝ᵥ e.first = 1 from testRow_one A.ht,sub_self]
  have hz : g ⬝ᵥ C.Z' = 1 := by
    rw [Z',dotProduct_sub,ht,show g = A.z - A.n from rfl,sub_dotProduct,C.zz,C.nz,zero_sub,zero_sub,neg_neg]
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ A.hl
  have hh := d.trace_identity (vecMulVec c.first A.l) (vecMulVec C.Z' o.o.h) (vecMulVec v g)
  rw [Matrix.mul_assoc,vecMulVec_mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,dotProduct_smul,
    smul_eq_mul,vecMulVec_mulVec,op_smul_eq_smul,hz,one_smul,hv,mul_one] at hh
  apply o.o.hh
  refine hh.trans (Finset.sum_eq_zero ?_)
  intro k _
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ A.l,
    mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ o.o.h]
  by_cases h0 : C.E k c.first = 0
  · change A.l ⬝ᵥ (d.U k *ᵥ c.first) = 0 at h0
    rw [h0,zero_mul,zero_mul]
  by_cases hv' : C.V k = 0
  · by_cases hk : k ∈ c.support
    · rw [on_anchor o.o o.ho v g ht k hk hv',mul_zero]
    rw [C.blind o.o o.ho ha k hk h0 hv',mul_zero,zero_mul]
  rw [b.visible hm hn he v g hx ht k h0 hv',mul_zero]

end Axes
end Chart
end Coords

theorem no_double [IsAlgClosed K] {a d : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (ξ i j : Fin 21)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hne : i ≠ j)
    (hξ : 2 ≤ (d.U ξ).rank)
    (h : R21.Joint.Dense (fun η => OpenAt p η ∧ DoubleAt d c ξ i j η)) : False := by
  obtain ⟨θ,_,hp,_⟩ := h 1 one_ne_zero
  have hθ := (hr.2.1 θ hp).1
  have hs := ho.1.1.1.1.1 θ hp
  obtain ⟨e⟩ := (hs.1.1 _ (cycle_mem (cycle_mem hd))).2
  have hR := (hs.2 _ (cycle_mem (cycle_mem hd))).1
  obtain ⟨A⟩ := coordinates hr hd c e hi hj hne hξ h
  obtain ⟨x,Z,hx,hzx,hnx,hzZ,hnZ⟩ := A.axes
  let C : A.Chart := ⟨x,Z,hx,hzx,hnx,hzZ,hnZ⟩
  obtain ⟨b⟩ := C.basis
  obtain ⟨m,n,hm,hn,he⟩ := b.different θ hθ hR
  exact b.finish hm hn he

#print axioms no_double
end R21.GD

