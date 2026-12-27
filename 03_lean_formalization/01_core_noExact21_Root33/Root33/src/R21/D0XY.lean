import R21.D0FCut
set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Mixed
variable {K J : Type*} [Field K] [Fintype J] {C : DoubleChart K J} (T : Mixed C)

theorem x_times_R (T : Mixed C) (v : J → K) (hv : v ∈ C.R) : C.x*v ∈ K ∙ (C.x*C.x) ⊔ C.F := by
  obtain ⟨a,b,c,d,rfl⟩ := T.vec v hv
  rw [mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (C.F.smul_mem _ ⟨_, C.YQ C.yY,rfl⟩))
    (Submodule.add_mem _ (Submodule.mem_sup_right (C.F.smul_mem _ ⟨_,T.hW.2,rfl⟩))
      (Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,_,C.F.smul_mem _ C.Fx,rfl⟩))

theorem xy_line (T : Mixed C) (h : C.P*C.Q = ⊤) : C.x*C.y ∈ K ∙ C.x := by
  classical
  by_contra hn
  let B := K ∙ (C.x*T.t) ⊔ (K ∙ (C.x*C.x) ⊔ C.F)
  have hl (p) (hp : p ∈ C.P) : p*C.x ∈ B := by
    rw [T.P_form] at hp
    obtain ⟨a,w,hw,rfl⟩ := expand_one hp
    obtain ⟨b,z,hz,rfl⟩ := expand_one hw
    have hs : b • T.h + z ∈ C.R :=
      C.R.add_mem (C.R.smul_mem _ T.hR) (C.X_le hz)
    rw [add_mul,smul_mul_assoc,mul_comm T.t C.x,mul_comm (b • T.h + z) C.x]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
      _,T.x_times_R _ hs,rfl⟩
  have hs : C.P*C.F ≤ B := by
    apply Submodule.mul_le.mpr
    intro p hp q hq
    rw [T.F_cut hn] at hq
    obtain ⟨a,u,hu,rfl⟩ := expand_one hq
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_left_comm p C.x,mul_comm p C.y]
    exact B.add_mem (B.smul_mem _ (Submodule.mem_sup_right (T.x_times_R _ (C.yP p hp))))
      (B.smul_mem _ (hl p hp))
  have hb := (C.F_budget h).trans ((Submodule.finrank_mono hs).trans (one_more _ _))
  have hi := one_more C.F (C.x*C.x)
  omega

theorem xy_zero (T : Mixed C) (h : C.P*C.Q = ⊤) : C.x*C.y = 0 := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (T.xy_line h)
  have hm : C.y*C.x ∈ K ∙ C.y := T.flip.xy_line (by change C.Q*C.P = ⊤; rw [mul_comm,h])
  rw [mul_comm,← ha] at hm
  by_cases h0 : a = 0
  · rw [← ha,h0,zero_smul]
  · exact (T.xny ((C.Y.smul_mem_iff h0).mp
      ((Submodule.span_singleton_le_iff_mem _ _).mpr C.yY hm))).elim

theorem FG (T : Mixed C) (h : C.P*C.Q = ⊤) :
    Disjoint C.F C.G ∧ C.F ⊔ C.G = C.R ∧ finrank K C.F = 2 ∧ finrank K C.G = 2 := by
  classical
  have he := T.xy_zero h
  have hd : Disjoint C.F C.G := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨q,_,rfl⟩ ⟨p,_,hp⟩
    change C.y*p = C.x*q at hp
    change C.x*q = 0
    ext i
    rcases mul_eq_zero.mp (show C.x i*C.y i = 0 from congrFun he i) with hx|hy
    · simp [hx]
    · rw [← hp];simp [hy]
  have hle := sup_le C.F_le C.G_le
  have hl := Submodule.finrank_mono hle
  have hh := Submodule.finrank_sup_add_finrank_inf_eq C.F C.G
  rw [hd.eq_bot,finrank_bot,add_zero] at hh
  have hr := T.rR
  have hf := C.F_two
  have hg : 2 ≤ finrank K C.G := C.flip.F_two
  exact ⟨hd,Submodule.eq_of_le_of_finrank_eq hle (by omega), by omega, by omega⟩

end Kernel21.D0.Mixed