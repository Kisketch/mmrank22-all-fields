import R21.D0Blocks111

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Mixed
variable {K J : Type*} [Field K] [Fintype J] {C : DoubleChart K J} (T : Mixed C)

theorem F_notconstant (full : C.P*C.Q = ⊤)
    {u v : J → K} (hu : u ∈ C.F) (hv : v ∈ C.G) (he : u+v = 1)
    (hc : T.h*u ∈ K ∙ u) : False := by
  classical
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hc
  obtain ⟨h1,h2⟩ := T.piece_id full hu hv he
  have hg : T.h*v ∈ C.G := by
    have hr := T.hR
    rw [← (T.FG full).2.1] at hr
    obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp hr
    rw [← hpq,add_mul,T.orthogonal_blocks full _ hp _ hv,mul_comm q,h2 _ hq,zero_add]
    exact hq
  have hne : T.h*v ∉ K ∙ v := by
    intro h
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp h
    have hh : T.h*T.h = a • (a • u) + b • (b • v) := by
      calc
        T.h*T.h = T.h*(T.h*(u+v)) := by rw [he,mul_one]
        _ = _ := by rw [mul_add T.h u, ← ha, ← hb, mul_add, mul_smul_comm, mul_smul_comm, ← ha, ← hb]
    exact T.h2 (C.RB (by rw [hh]; exact C.R.add_mem (C.R.smul_mem _
      (C.R.smul_mem _ (C.F_le hu))) (C.R.smul_mem _ (C.R.smul_mem _ (C.G_le hv)))))
  have hn : C.y ∈ K ∙ v := by
    by_contra h
    exact hne (T.flip.F_constant (by change C.Q*C.P = ⊤; rw [mul_comm,full])
      hv hu ((add_comm _ _).trans he) h)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hn
  have hb0 : b ≠ 0 := by
    intro h
    have hy0 : C.y = 0 := by rw [← hb,h,zero_smul]
    exact C.ny (by rw [hy0];exact Submodule.zero_mem _)
  have ht : v*T.t ∈ C.R := by
    apply (C.R.smul_mem_iff hb0).mp
    rw [← smul_mul_assoc,hb]
    exact C.yP _ T.tP
  let g := T.h - a • (1 : J → K)
  have hgu : g*u = 0 := by
    unfold g
    rw [sub_mul,smul_mul_assoc,one_mul,ha,sub_self]
  have hgv : g*v = g := by
    have h : g*u + g*v = g := by rw [← mul_add,he,mul_one]
    rwa [hgu,zero_add] at h
  have hgt : g*T.t ∈ T.H := by
    have h : g*(v*T.t) ∈ T.H := by
      unfold g
      rw [sub_mul,smul_mul_assoc,one_mul]
      exact T.H.sub_mem (T.h_mul _ ht) (Submodule.mem_sup_right (C.R.smul_mem _ ht))
    rwa [← mul_assoc,hgv] at h
  obtain ⟨k,z,hz,heq⟩ := expand_one hgt
  have hmem : T.h * (T.t - k • T.h) ∈ C.B := by
    have h : T.h * (T.t - k • T.h) = z + a • T.t := by
      unfold g at heq
      rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_iff_eq_add] at heq
      rw [mul_sub,mul_smul_comm,heq,add_assoc,add_sub_cancel_left]
    rw [h]
    exact C.B.add_mem (C.RB hz) (C.B.smul_mem _ (C.P_le T.tP))
  have hx : T.t - k • T.h ∈ C.X :=
    C.flip.product_nz T.h _ T.hW.2 T.hy (C.P.sub_mem T.tP (C.P.smul_mem _ T.hW.1)) hmem
  exact T.tR (by simpa using C.R.add_mem (C.X_le hx) (C.R.smul_mem k T.hR))

theorem impossible (T : Mixed C) (full : C.P*C.Q = ⊤) : False := by
  classical
  have hm := C.oneR
  rw [← (T.FG full).2.1] at hm
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm
  have hx : C.x ∈ K ∙ u := by
    by_contra hn
    exact T.F_notconstant full hu hv he (T.F_constant full hu hv he hn)
  have hy : C.y ∈ K ∙ v := by
    by_contra hn
    have hf : C.flip.P * C.flip.Q = ⊤ := by change C.Q * C.P = ⊤; rw [mul_comm,full]
    have hvu := (add_comm _ _).trans he
    exact T.flip.F_notconstant hf hv hu hvu (T.flip.F_constant hf hv hu hvu hn)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hy
  have ha0 : a ≠ 0 := by intro h; apply x0 C; rw [← ha,h,zero_smul]
  have hxu := (C.X.smul_mem_iff ha0).mp (show a • u ∈ C.X by rw [ha];exact C.xX)
  have hxv : v ∈ C.X := by
    have h := C.X.sub_mem C.unitX hxu
    rwa [← he, add_sub_cancel_left] at h
  have hyx : C.y ∈ C.X := by rw [← hb]; exact C.X.smul_mem _ hxv
  exact T.flip.xny hyx

end Kernel21.D0.Mixed