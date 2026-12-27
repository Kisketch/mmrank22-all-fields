import R21.GDSample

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

noncomputable abbrev Z' := e.first - C.Z

theorem lift_s (o : Column d c ξ i j η) (ho : o.Linked e A.t A.l) :
    ∃ q w : K, q ≠ 0 ∧ o.J.val *ᵥ A.l = q • e.first ∧
      o.J.val *ᵥ A.s = q • C.Z' + w • C.x := by
  obtain ⟨_,_,_,_,q,hq,hJl,_,hz,_,hn⟩ := A.act o ho
  have h0 : A.z ⬝ᵥ e.first = 1 := testRow_one A.he
  have h1 : A.n ⬝ᵥ e.first = 1 := testRow_one A.ht
  obtain ⟨w,hw⟩ := C.along (o.J.val *ᵥ A.s - q • C.Z')
    (by rw [Z',dotProduct_sub,hz,dotProduct_smul,dotProduct_sub,C.zz,h0,sub_zero,
      smul_eq_mul,mul_one,sub_self])
    (by rw [Z',dotProduct_sub,hn,dotProduct_smul,dotProduct_sub,C.nz,h1,sub_self,smul_zero,sub_zero])
  exact ⟨q,w,hq,hJl,by rw [← hw,add_comm,sub_add_cancel]⟩

noncomputable def trap (m : Fin 21) : Form K :=
  let i := if h : d.V m *ᵥ C.Z' ≠ 0 then Classical.choose (Function.ne_iff.mp h) else (0 : Fin 3)
  (d.V m *ᵥ C.Z') i • C.E m - C.T m i • readForm (d.U m) A.s

theorem trap_p (m : Fin 21) (hm : m ∉ c.support) (he : C.E m c.first ≠ 0)
    (hv : d.V m *ᵥ C.Z' ≠ 0) : C.trap m ≠ 0 := by
  let i := Classical.choose (Function.ne_iff.mp hv)
  have hi : (d.V m *ᵥ C.Z') i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp hv)
  intro hz
  have h0 := DFunLike.congr_fun hz c.first
  have hs : readForm (d.U m) A.s c.first = 0 := A.skip m hm
  simp only [trap,dif_pos hv,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.zero_apply,
    hs,mul_zero,sub_zero,smul_eq_mul] at h0
  exact mul_ne_zero hi he h0

theorem blind (o : Column d c ξ i j η) (ho : o.Linked e A.t A.l)
    (havoid : ∀ m, C.trap m ≠ 0 → C.trap m η ≠ 0)
    (m : Fin 21) (hm : m ∉ c.support) (he : C.E m c.first ≠ 0)
    (hx : C.V m = 0) : o.h ⬝ᵥ (d.V m *ᵥ C.Z') = 0 := by
  by_cases hz : d.V m *ᵥ C.Z' = 0
  · rw [hz,dotProduct_zero]
  obtain ⟨u,_,_,_,_,hux,_⟩ := C.motion o ho
  have hv : d.V m *ᵥ (o.J.val *ᵥ o.a) = 0 := by
    change d.V m *ᵥ o.x = 0
    rw [hux,mulVec_smul,show d.V m *ᵥ C.x = 0 from hx,smul_zero]
  by_cases ha : o.a ⬝ᵥ (d.U m *ᵥ η) = 0
  · obtain ⟨q,w,hq,hJl,hJs⟩ := C.lift_s o ho
    let s := readForm (d.U m) A.s η
    let l := C.E m η
    have heq := o.dense_in (l • A.s - s • A.l) m ha (by
      rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
      exact sub_eq_zero.mpr (mul_comm l s))
    simp only [mulVec_sub,mulVec_smul,hJs,hJl,mulVec_add,show d.V m *ᵥ C.x = 0 from hx,
      smul_zero,add_zero] at heq
    apply False.elim
    apply havoid m (C.trap_p m hm he hz)
    let i := Classical.choose (Function.ne_iff.mp hz)
    have h0 := congrFun heq i
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h0
    simp only [trap,dif_pos hz,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    change (d.V m *ᵥ C.Z') i * l - C.T m i * s = 0
    apply mul_left_cancel₀ hq
    rw [Z',mulVec_sub,Pi.sub_apply]
    unfold T
    linear_combination h0
  have h1 := o.raw_pair.2.2.2 m o.a
  rw [hv,dotProduct_zero,dotProduct_zero,mul_zero,add_zero] at h1
  have h0 := (mul_eq_zero.mp h1.symm).resolve_left ha
  have h2 := o.raw_pair.2.2.2 m ((↑(o.J⁻¹) : Mat K) *ᵥ C.Z')
  rw [show o.J.val *ᵥ ((↑(o.J⁻¹) : Mat K) *ᵥ C.Z') = C.Z' by rw [mulVec_mulVec,Units.mul_inv,one_mulVec],hv,dotProduct_zero,mul_zero,add_zero,h0,mul_zero] at h2
  exact h2

end Chart
end Coords
end R21.GD

