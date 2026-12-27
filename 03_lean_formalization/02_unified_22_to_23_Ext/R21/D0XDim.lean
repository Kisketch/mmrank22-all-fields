import R21.D0N

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem two_fill {x y : J → K} (hx : x ≠ 0) (hy : y ∉ K ∙ x) (S : Submodule K (J → K))
    (hS : finrank K S ≤ 2) (hx' : x ∈ S) (hy' : y ∈ S) :
    S = K ∙ y ⊔ K ∙ x := by
  have hl := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy')
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx')
  exact (Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    (by rw [line_sum _ hy,finrank_span_singleton hx]; exact hS))).symm

namespace Mixed
variable {C : DoubleChart K J} (T : Mixed C)

theorem x0 (C : DoubleChart K J) : C.x ≠ 0 := by
  intro h
  exact C.nx (by rw [h];exact Submodule.zero_mem _)

theorem Nzero (a b : K) (hz : a • T.h + b • (1 : J → K) ∈ T.Nspace) :
    a = 0 ∧ b = 0 := by
  have hm : T.n * (a • T.h + b • (1 : J → K)) ∈ T.H := hz.2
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

theorem xh_cut (hxy : C.x*C.y ∉ K ∙ C.x) :
    T.h*C.x ∈ K ∙ (C.x*C.y) ⊔ K ∙ C.x := by
  classical
  rw [mul_comm T.h C.x]
  by_cases hy : C.y*C.y ∈ T.H
  · rw [← two_fill (x0 C) hxy T.Nspace T.Ndim T.xN (T.xyN hy)]
    exact T.xhN
  obtain ⟨a,b,c,d,he⟩ := T.vec _ T.xh
  have hY : C.y*(C.x*T.h) ∈ T.H := by
    rw [mul_comm, mul_right_comm, mul_comm (C.x*C.y)]
    exact T.h_mul _ (C.xQ _ (C.YQ C.yY))
  rw [he,mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    mul_one] at hY
  have ha : a = 0 := by
    by_contra hn
    apply hy
    apply (T.H.smul_mem_iff hn).mp
    have hr : b • (C.y*T.h) + (c • (C.y*C.x) + d • C.y) ∈ C.R :=
      C.R.add_mem (C.R.smul_mem _ T.yh)
        (C.R.add_mem (C.R.smul_mem _ (C.yP _ (C.XP C.xX))) (C.R.smul_mem _ (C.Y_le C.yY)))
    exact (T.H.add_mem_iff_left (Submodule.mem_sup_right hr)).mp hY
  rw [ha,zero_smul,zero_add,← add_assoc,add_right_comm] at he
  have hz := T.xhN
  rw [he] at hz
  have hbd := T.Nzero b d ((T.Nspace.add_mem_iff_left (T.Nspace.smul_mem c T.xN)).mp hz)
  rw [he,hbd.1,hbd.2,zero_smul,zero_smul,add_zero,zero_add]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)

end Mixed
end Kernel21.D0