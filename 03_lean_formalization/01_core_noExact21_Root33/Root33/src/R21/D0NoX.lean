import R21.D0NoY

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Tail
variable {K J : Type*} [Field K] [Fintype J] {C : SingleChart K J} (T : Tail C)

theorem belongs_W (v : J → K) (hv : v ∈ D C) (h : T.y*v ∈ D C) :
    v ∈ C.W := by
  obtain ⟨a,b,c,d,rfl⟩ := T.spanD hv
  rw [mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    mul_one,mul_comm T.y T.x] at h
  rw [(D C).add_mem_iff_right ((D C).smul_mem _ T.yhD),
    (D C).add_mem_iff_right ((D C).smul_mem _ (T.VD T.xyV)),
    (D C).add_mem_iff_left ((D C).smul_mem _ T.yD)] at h
  have h0 : c = 0 := by
    by_contra h'
    exact T.not_y2 (((D C).smul_mem_iff h').mp h)
  rw [h0,zero_smul,zero_add]
  exact C.W.add_mem (C.W.smul_mem _ T.hh) (C.W.add_mem
    (C.W.smul_mem _ ⟨C.hXP T.hx,T.xD.1⟩) (C.W.smul_mem _ C.oneW))

theorem x2X : T.x*T.x ∈ C.X := by
  have h : T.y*(T.x*T.x) ∈ D C := by
    rw [mul_left_comm,mul_comm T.y T.x]
    exact T.VD (T.xV _ T.xyV)
  exact C.inX _ T.x2 (T.belongs_W _ (T.VD T.x2) h).1

theorem zero_multiplier : ∃ n ∈ C.Q, n ∉ D C ∧ T.x*n = 0 := by
  classical
  have hne : ¬ C.Q ≤ D C := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [C.rQ,T.D_dim] at hh
    omega
  obtain ⟨n,hn,h0⟩ := IsConcreteLE.not_le_iff_exists.mp hne
  obtain ⟨w,hw,he⟩ := stable_lift (D C) T.x n T.xDstable (T.xe_square T.x2X n hn)
  refine ⟨n-w,C.Q.sub_mem hn hw.1,?_,by rw [mul_sub,he,sub_self]⟩
  intro h
  exact h0 (by simpa using (D C).add_mem h hw)

theorem xhX : T.x*T.h ∈ C.X := by
  have h : T.y*(T.x*T.h) ∈ D C := by
    rw [mul_left_comm]
    exact T.xDstable _ T.yhD
  have hw := T.belongs_W _ T.xh h
  rw [T.W_form] at hw
  obtain ⟨c,v,hv,he⟩ := expand_one hw
  obtain ⟨n,hn,hn',hz⟩ := T.zero_multiplier
  have hu : c • (T.h*n) ∈ C.R := by
    have hh : (T.x*T.h)*n = 0 := by rw [mul_comm T.x, mul_assoc, hz, mul_zero]
    rw [he,add_mul,smul_mul_assoc] at hh
    rw [eq_neg_of_add_eq_zero_left hh]
    exact C.R.neg_mem (C.left (Submodule.mul_mem_mul hv hn))
  have hc : c = 0 := by
    by_contra hne
    have hmem := (C.R.smul_mem_iff hne).mp hu
    have h1 := T.test n 0 hn C.Q.zero_mem (by rw [mul_zero,add_zero]; exact hmem)
    exact hn' (T.VD h1.1)
  rwa [he,hc,zero_smul,zero_add]

theorem multiples :
    T.x*T.h ∈ K ∙ T.x ∧ ∃ k : K, k ≠ 0 ∧ T.x*T.x = k • T.x := by
  classical
  obtain ⟨n,_,hn,hz⟩ := T.zero_multiplier
  have hn0 : n ≠ 0 := by
    intro h; apply hn; rw [h]; exact Submodule.zero_mem _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn0
  have hxi : T.x i = 0 := (mul_eq_zero.mp (show T.x i * n i = 0 from congrFun hz i)).resolve_right hi
  have line (v) (hv : T.x*v ∈ C.X) : T.x*v ∈ K ∙ T.x := by
    obtain ⟨a,b,he⟩ := axis_decompose C.hX C.rX T.hx T.hx' hv
    have h := congrFun he i
    simp [hxi] at h
    rw [he,← h,zero_smul,add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (line T.x T.x2X)
  refine ⟨line T.h T.xhX,k,?_,hk.symm⟩
  intro h
  rw [h,zero_smul] at hk
  have he : T.x = 0 := by
    funext j
    have hh : T.x j * T.x j = 0 := congrFun hk.symm j
    exact (mul_eq_zero.mp hh).elim id id
  exact T.hx' (by rw [he]; exact Submodule.zero_mem _)

end Kernel21.D0.Tail