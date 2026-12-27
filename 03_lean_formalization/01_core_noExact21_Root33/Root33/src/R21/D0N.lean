import R21.D0MixedBasis

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem bound_two (R : Submodule K (J → K)) (hr : finrank K R = 4)
    (h : J → K) (hh : h ∈ R) (hn : h ∉ K ∙ (1 : J → K))
    (h1 : (1 : J → K) ∈ R) (A : Submodule K (J → K)) (ha : A ≤ R)
    (hz : ∀ a b : K, a • h + b • (1 : J → K) ∈ A → a = 0 ∧ b = 0) :
    finrank K A ≤ 2 := by
  classical
  let W := K ∙ h ⊔ K ∙ (1 : J → K)
  have h0 : (1 : J → K) ≠ 0 := by
    intro h'
    have hh : h = 0 := by
      calc
        h = h * 1 := (mul_one _).symm
        _ = 0 := by rw [h',mul_zero]
    exact hn (by rw [hh]; exact Submodule.zero_mem _)
  have hd : Disjoint W A := by
    rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨a,x,hx,rfl⟩ := expand_one hw
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨ha,hb⟩ := hz a b hw'
    rw [ha,hb,zero_smul,zero_smul,add_zero]
  have hi : W ⊔ A ≤ R := sup_le (sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hh)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)) ha
  have hm := Submodule.finrank_sup_add_finrank_inf_eq W A
  rw [hd.eq_bot,finrank_bot,add_zero,show finrank K W = 2 by
    unfold W;rw [line_sum _ hn,finrank_span_singleton h0]] at hm
  have hb := Submodule.finrank_mono hi
  omega

namespace Mixed
variable {C : DoubleChart K J} (T : Mixed C)

def Nspace := C.R ⊓ T.H.comap (LinearMap.mulLeft K T.n)

theorem h_inter_B {w : J → K} (h : w ∈ T.H) (hb : w ∈ C.B) : w ∈ C.R := by
  obtain ⟨a,u,hu,rfl⟩ := expand_one h
  have hm := (C.B.add_mem_iff_left (C.RB hu)).mp hb
  have ha : a = 0 := Classical.byContradiction fun hn => T.h2 ((C.B.smul_mem_iff hn).mp hm)
  rwa [ha,zero_smul,zero_add]

theorem Ndim : finrank K T.Nspace ≤ 2 := by
  classical
  apply bound_two C.R T.rR T.h T.hR T.hc C.oneR _ inf_le_left
  intro a b h
  have hm : T.n * (a • T.h + b • (1 : J → K)) ∈ T.H := h.2
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one,mul_comm T.n T.h] at hm
  obtain ⟨k,u,hu,he⟩ := expand_one hm
  have hH : T.h*(a • T.n - k • T.h) ∈ C.B := by
    have h0 : T.h*(a • T.n - k • T.h) = u - b • T.n := by
      rw [mul_sub,mul_smul_comm,mul_smul_comm]
      rw [sub_eq_sub_iff_add_eq_add,he,add_comm]
    rw [h0]
    exact C.B.sub_mem (C.RB hu) (C.B.smul_mem _ (C.Q_le T.nQ))
  have hy := C.product_nz T.h _ T.hW.1 T.hx
    (C.Q.sub_mem (C.Q.smul_mem a T.nQ) (C.Q.smul_mem k T.hW.2)) hH
  have ha : a = 0 := by
    by_contra hn
    apply T.nR
    apply (C.R.smul_mem_iff hn).mp
    simpa using C.R.add_mem (C.Y_le hy) (C.R.smul_mem k T.hR)
  have hb : b • T.n ∈ T.H := by
    rw [ha,zero_smul,zero_add] at he
    rw [he]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨k,rfl⟩,_,hu,rfl⟩
  exact ⟨ha,Classical.byContradiction fun hn => T.nR ((C.R.smul_mem_iff hn).mp
    (T.h_inter_B hb (C.B.smul_mem _ (C.Q_le T.nQ))))⟩

theorem xN : C.x ∈ T.Nspace := by
  refine ⟨C.X_le C.xX,?_⟩
  change T.n*C.x ∈ T.H
  rw [mul_comm]
  exact Submodule.mem_sup_right (C.xQ _ T.nQ)

theorem xhN : C.x*T.h ∈ T.Nspace := by
  refine ⟨T.xh,?_⟩
  change T.n*(C.x*T.h) ∈ T.H
  rw [mul_comm C.x T.h,mul_left_comm,mul_comm T.n C.x]
  exact T.h_mul _ (C.xQ _ T.nQ)

theorem xyN (hy : C.y*C.y ∈ T.H) : C.x*C.y ∈ T.Nspace := by
  refine ⟨C.XY (Submodule.mul_mem_mul C.xX C.yY),?_⟩
  change T.n*(C.x*C.y) ∈ T.H
  rw [mul_comm C.x C.y,mul_left_comm,mul_comm T.n C.x]
  obtain ⟨a,b,c,d,he⟩ := T.vec _ (C.xQ _ T.nQ)
  rw [he,mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one]
  exact T.H.add_mem (T.H.smul_mem _ hy) (T.H.add_mem
    (T.H.smul_mem _ (Submodule.mem_sup_right T.yh)) (T.H.add_mem
      (T.H.smul_mem _ (Submodule.mem_sup_right (C.yP _ (C.XP C.xX))))
      (T.H.smul_mem _ (Submodule.mem_sup_right (C.Y_le C.yY)))))

end Mixed
end Kernel21.D0