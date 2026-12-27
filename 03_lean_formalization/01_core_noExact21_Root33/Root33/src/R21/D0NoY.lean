import R21.D0YLow

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Tail
variable {K J : Type*} [Field K] [Fintype J] {C : SingleChart K J} (T : Tail C)

theorem xyV : T.x*T.y ∈ C.V := by
  have hyh : T.y*T.h ∈ C.U := by rw [mul_comm]; exact T.PY (Submodule.mul_mem_mul T.hh.1 T.hy)
  apply T.h_test _ (T.xQ _ T.yD.1)
  rw [mul_left_comm,mul_comm T.h]
  exact T.xU _ hyh

theorem yhD : T.y*T.h ∈ D C := by
  apply T.x_test
  · rw [mul_comm]
    exact T.PY (Submodule.mul_mem_mul T.hh.1 T.hy)
  rw [← mul_assoc,mul_comm]
  exact UR C (T.hV_mem _ T.xyV)

theorem y_free : T.y ∉ K ∙ (1 : J → K) :=
  fun h => T.hy' ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX h)

theorem xV (v : J → K) (hv : v ∈ C.V) : T.x*v ∈ C.V := by
  unfold SingleChart.V at hv
  rw [← C.dim_plane T.x T.hx T.xY] at hv
  obtain ⟨k,b,hb,rfl⟩ := expand_one hv
  obtain ⟨a,c,rfl⟩ := axis_decompose C.hY C.rY T.hy T.y_free hb
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one]
  exact C.V.add_mem (C.V.smul_mem _ T.x2) (C.V.add_mem (C.V.smul_mem _ T.xyV)
    (C.V.smul_mem _ (Submodule.mem_sup_left T.hx)))

theorem xDstable (v : J → K) (hv : v ∈ D C) : T.x*v ∈ D C := by
  rw [T.D_form] at hv
  obtain ⟨k,b,hb,rfl⟩ := expand_one hv
  rw [mul_add,mul_smul_comm]
  exact (D C).add_mem ((D C).smul_mem _ T.xh) (T.VD (T.xV b hb))

theorem spanD (T : Tail C) {w : J → K} (hw : w ∈ D C) :
    ∃ a b c d : K, w = a • T.h + (b • T.x + (c • T.y + d • (1 : J → K))) := by
  rw [T.D_form] at hw
  obtain ⟨a,v,hv,rfl⟩ := expand_one hw
  unfold SingleChart.V at hv
  rw [← C.dim_plane T.x T.hx T.xY] at hv
  obtain ⟨b,y,hy,rfl⟩ := expand_one hv
  obtain ⟨c,d,rfl⟩ := axis_decompose C.hY C.rY T.hy T.y_free hy
  exact ⟨a,b,c,d,rfl⟩

theorem not_y_stable (stable : ∀ w ∈ D C, T.y*w ∈ D C) : False := by
  classical
  obtain ⟨k,hk⟩ := T.yu
  let z := T.y - k • (1 : J → K)
  have hn : z ≠ 0 := by
    intro h
    exact T.y_free (Submodule.mem_span_singleton.mpr ⟨k,(sub_eq_zero.mp h).symm⟩)
  have hs (w) (hw : w ∈ D C) : z*w ∈ D C := by
    unfold z
    rw [sub_mul,smul_mul_assoc,one_mul]
    exact (D C).sub_mem (stable w hw) ((D C).smul_mem _ hw)
  have hzh := hs T.h T.hD
  have hh : T.h*(z*T.u) + T.u*(-(z*T.h)) ∈ C.R := by
    rw [mul_neg, ← sub_eq_add_neg, mul_left_comm, mul_left_comm T.u,
      mul_comm T.h T.u, sub_self]
    exact C.R.zero_mem
  obtain ⟨hzu,hhy⟩ := T.test (z*T.u) (-(z*T.h)) hk.1 (C.Q.neg_mem hzh.1) hh
  have hmem : z*T.h ∈ C.Y := C.Y.neg_mem_iff.mp hhy
  have hV (v) (hv : v ∈ C.V) (d) (hd : d ∈ D C) : v*d ∈ D C := by
    unfold SingleChart.V at hv
    rw [← C.dim_plane T.x T.hx T.xY] at hv
    obtain ⟨a,b,hb,rfl⟩ := expand_one hv
    obtain ⟨c,l,rfl⟩ := axis_decompose C.hY C.rY T.hy T.y_free hb
    rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul]
    exact (D C).add_mem ((D C).smul_mem _ (T.xDstable d hd))
      ((D C).add_mem ((D C).smul_mem _ (stable d hd)) ((D C).smul_mem _ hd))
  have hline (v) (hv : v ∈ C.V) : z*v ∈ C.Y := by
    have hQv := T.VD hv
    have h' : T.u * (z*v) ∈ C.R := by
      rw [← mul_assoc, mul_comm T.u, mul_comm (z*T.u)]
      exact C.qR (hV v hv _ hk).1
    exact (T.test 0 _ C.Q.zero_mem (hs v hQv).1 (by rw [mul_zero,zero_add]; exact h')).2
  have him (v) (hv : v ∈ D C) : z*v ∈ C.Y := by
    rw [T.D_form] at hv
    obtain ⟨a,w,hw,rfl⟩ := expand_one hv
    rw [mul_add,mul_smul_comm]
    exact C.Y.add_mem (C.Y.smul_mem _ hmem) (hline _ hw)
  have hzero : ∃ i, z i = 0 := by
    by_contra! h
    obtain ⟨w,hw,he⟩ := stable_lift (D C) z T.u hs hk
    have eq : w = T.u := funext fun i => mul_left_cancel₀ (h i) (congrFun he i)
    exact T.hu' (eq ▸ hw.1)
  obtain ⟨i,hi⟩ := hzero
  apply T.yu_rank k hk
  intro w hw
  have hz : z ∈ C.Y := C.Y.sub_mem T.hy (C.Y.smul_mem _ C.hY)
  have h1 : z ∉ K ∙ (1 : J → K) := by
    intro h
    have h0 : k • (1 : J → K) ∈ K ∙ (1 : J → K) := Submodule.mem_span_singleton.mpr ⟨k,rfl⟩
    exact T.y_free (by simpa [z] using (K ∙ (1 : J → K)).add_mem h h0)
  obtain ⟨a,b,he⟩ := axis_decompose C.hY C.rY hz h1 (him _ hw)
  have h0 := congrFun he i
  simp [hi] at h0
  change z*w ∈ K ∙ z
  rw [he,← h0,zero_smul,add_zero]
  exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩

theorem not_y2 : T.y*T.y ∉ D C := by
  intro hy2
  apply T.not_y_stable
  intro w hw
  obtain ⟨a,b,c,d,rfl⟩ := T.spanD hw
  rw [mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
    mul_one,mul_comm T.y T.x]
  exact (D C).add_mem ((D C).smul_mem _ T.yhD) ((D C).add_mem
    ((D C).smul_mem _ (T.VD T.xyV))
    ((D C).add_mem ((D C).smul_mem _ hy2) ((D C).smul_mem _ T.yD)))

end Kernel21.D0.Tail