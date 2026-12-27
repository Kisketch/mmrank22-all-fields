import R21.NFiber
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

namespace Fiber
variable (C : Fiber d η)

abbrev I := ↥(axisSet d η C.y)
noncomputable abbrev x := C.J.val *ᵥ C.a
noncomputable abbrev col (i : C.I) := d.V i.val *ᵥ C.x
noncomputable abbrev extra (i : C.I) := C.f ⬝ᵥ (d.V i.val *ᵥ (C.J.val *ᵥ C.u))
noncomputable def image2 (i : C.I) : Fin 2 → K := ![C.h ⬝ᵥ C.col i,C.f ⬝ᵥ C.col i]
noncomputable def image3 (i : C.I) : Fin 3 → K := ![C.h ⬝ᵥ C.col i,C.f ⬝ᵥ C.col i,C.extra i]

theorem kills (i : C.I) (w : ProfileCol K) (hw : C.y ⬝ᵥ w = 0) :
    C.h ⬝ᵥ (d.V i.val *ᵥ (C.J.val *ᵥ w)) = 0 := by
  have he := C.hp.2.2.2 i.val w
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp i.property
  rwa [hw,zero_mul,add_zero,← hr,dotProduct_smul,dotProduct_comm w,hw,smul_zero,zero_mul] at he

theorem expand_at (t : ProfileCol K) :
    ∃ l m : K, ∀ i : C.I, C.h ⬝ᵥ (d.V i.val *ᵥ t) = l * (C.h ⬝ᵥ C.col i) ∧
      C.f ⬝ᵥ (d.V i.val *ᵥ t) = l * (C.f ⬝ᵥ C.col i) + m * C.extra i := by
  obtain ⟨B,h0,h1,h2⟩ := make_basis C.u C.v C.a (dotProductBilin K K C.y) C.hu C.hv C.ha C.hi
  let w := (↑(C.J⁻¹) : Mat K) *ᵥ t
  have ht : t = C.J.val *ᵥ w := by unfold w;rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
  refine ⟨B.coord 2 w,B.coord 0 w,?_⟩
  intro i
  rw [expand_basis B w,h0,h1,h2] at ht
  rw [ht]
  simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,C.kills i _ C.hu,C.kills i _ C.hv,
    C.vanish i.val i.property,mul_zero,zero_add,add_zero,smul_eq_mul,col,x,extra,add_comm,and_self]

theorem triple_ind : LinearIndependent K C.image3 := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz i
  have h0 : ∑ j : C.I, z j * (C.h ⬝ᵥ C.col j) = 0 := by
    simpa [Finset.sum_apply,image3] using congrFun hz 0
  have h1 : ∑ j : C.I, z j * (C.f ⬝ᵥ C.col j) = 0 := by
    simpa [Finset.sum_apply,image3] using congrFun hz 1
  have h2 : ∑ j : C.I, z j * C.extra j = 0 := by
    simpa [Finset.sum_apply,image3] using congrFun hz 2
  have he : z = 0 := by
    apply restricted_zero C.hn C.core C.hf C.ht C.a C.y C.h C.f C.ha C.b C.hb C.hl
      C.hp.1 C.hp.2.1 C.hp.2.2.1 i.val i.property
    · intro t
      obtain ⟨l,m,ht⟩ := C.expand_at t
      simp_rw [fun j => (ht j).1, mul_left_comm (z _) l]
      rw [← Finset.mul_sum,h0,mul_zero]
    intro t
    obtain ⟨l,m,ht⟩ := C.expand_at t
    simp_rw [fun j => (ht j).2,mul_add,mul_left_comm (z _) l,mul_left_comm (z _) m]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h1,h2,mul_zero,mul_zero,zero_add]
  exact congrFun he i

theorem card_le : Fintype.card C.I ≤ 3 := by
  simpa [Module.finrank_fintype_fun_eq_card] using C.triple_ind.fintype_card_le_finrank

#print axioms triple_ind
#print axioms card_le
end Fiber
end R21.Terminal
