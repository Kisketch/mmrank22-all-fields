import R21.NImage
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

theorem row_span (w : ProfileCol K) (hw : η ⬝ᵥ w = 0) :
    ∃ l m : K, w = l • C.h + m • C.f := by
  have hle : Submodule.span K (Set.range ![C.h,C.f]) ≤ coordinateHyperplane η := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact C.hp.1
    exact C.hp.2.1
  have hd : finrank K (coordinateHyperplane η) = 2 :=
    Nat.add_right_cancel (finrank_coordinateHyperplane_add_one η C.hn)
  have he := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card C.hp.2.2.1,Fintype.card_fin,hd])
  rw [show Set.range ![C.h,C.f] = {C.h,C.f} by ext t;simp [or_comm]] at he
  have hm : w ∈ coordinateHyperplane η := hw
  rw [← he] at hm
  obtain ⟨l,m,h⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨l,m,h.symm⟩

theorem plane_rel (hd : ¬ LinearIndependent K C.image2) :
    ∃ z : C.I → K, (∑ i, z i * C.extra i) ≠ 0 ∧
      ∀ w : ProfileCol K, η ⬝ᵥ w = 0 → ∑ i, z i * (w ⬝ᵥ C.col i) = 0 := by
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨z,hz,i,hi⟩ := hd
  have h0 : ∑ j : C.I, z j * (C.h ⬝ᵥ C.col j) = 0 := by
    simpa [Finset.sum_apply,image2] using congrFun hz 0
  have h1 : ∑ j : C.I, z j * (C.f ⬝ᵥ C.col j) = 0 := by
    simpa [Finset.sum_apply,image2] using congrFun hz 1
  refine ⟨z,?_,?_⟩
  · intro he
    apply hi
    apply Fintype.linearIndependent_iff.mp C.triple_ind z _ i
    funext k
    fin_cases k <;> simp [Finset.sum_apply,image3,h0,h1,he,-mulVec_mulVec]
  intro w hw
  obtain ⟨l,m,rfl⟩ := C.row_span w hw
  simp_rw [add_dotProduct,smul_dotProduct,smul_eq_mul,mul_add,
    mul_left_comm (z _) l,mul_left_comm (z _) m]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h0,h1,mul_zero,mul_zero,zero_add]

theorem first_along (hd : ¬ LinearIndependent K C.image2)
    (z : Triple (Rows η)) (hz : ∀ i ∈ axisSet d η C.y, KilledAt d η C.J C.a C.u C.v i z) :
    ∃ l : K, z.1.val = l • C.h := by
  obtain ⟨w,hw,he⟩ := C.plane_rel hd
  obtain ⟨l,m,hl⟩ := C.row_span z.1.val z.1.property
  have kill (i : C.I) : m * C.extra i + z.2.2.val ⬝ᵥ C.col i = 0 := by
    have hh := (hz i.val i.property).1
    rw [hl,add_dotProduct,smul_dotProduct,smul_dotProduct,C.kills i _ C.hu,smul_zero,zero_add,smul_eq_mul] at hh
    exact hh
  have h : ∑ i, w i * (m * C.extra i + z.2.2.val ⬝ᵥ C.col i) = 0 :=
    Finset.sum_eq_zero (by intro i _; rw [kill,mul_zero])
  simp_rw [mul_add,mul_left_comm (w _) m] at h
  rw [Finset.sum_add_distrib,← Finset.mul_sum,he _ z.2.2.property,add_zero] at h
  exact ⟨l,by rw [hl,(mul_eq_zero.mp h).resolve_right hw,zero_smul,add_zero]⟩

#print axioms first_along
end Fiber
end R21.Terminal
