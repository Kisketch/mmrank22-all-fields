import R21.D0Tail

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Tail
variable {K J : Type*} [Field K] [Fintype J] {C : SingleChart K J} (T : Tail C)

def wide := K ∙ (T.x*T.u) ⊔ C.R

theorem xU (w : J → K) (hw : w ∈ C.U) : T.x*w ∈ T.wide := by
  rw [T.U_form] at hw
  obtain ⟨k,d,hd,rfl⟩ := expand_one hw
  rw [mul_add,mul_smul_comm]
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨k,rfl⟩,
    _,UR C (T.xQ d hd.1),rfl⟩

theorem x_test (w : J → K) (hw : w ∈ C.U) (h : T.x*w ∈ C.R) : w ∈ D C := by
  rw [T.U_form] at hw
  obtain ⟨k,d,hd,rfl⟩ := expand_one hw
  rw [mul_add,mul_smul_comm,C.R.add_mem_iff_left (UR C (T.xQ d hd.1))] at h
  have hn : T.x*T.u ∉ C.R := by
    intro hh
    apply T.xY
    exact (T.test 0 T.x C.Q.zero_mem T.xD.1 (by rw [mul_zero,zero_add,mul_comm]; exact hh)).2
  have hk : k = 0 := by
    by_contra h0
    exact hn ((C.R.smul_mem_iff h0).mp h)
  rwa [hk,zero_smul,zero_add]

theorem h_test (w : J → K) (hw : w ∈ C.U) (h : T.h*w ∈ T.wide) : w ∈ C.V := by
  rw [T.U_form] at hw
  obtain ⟨a,d,hd,rfl⟩ := expand_one hw
  obtain ⟨b,v,hv,he⟩ := expand_one h
  have hb : a • T.h - b • T.x ∈ C.Q := C.Q.sub_mem (C.Q.smul_mem _ T.hh.2)
    (C.Q.smul_mem _ T.xD.1)
  have hm : T.h*d + T.u*(a • T.h - b • T.x) ∈ C.R := by
    have h' : T.h*d + T.u*(a • T.h - b • T.x) =
        T.h*(a • T.u+d) - b • (T.x*T.u) := by
      rw [mul_sub,mul_smul_comm,mul_smul_comm,mul_add,mul_smul_comm,mul_comm T.u T.h,
        mul_comm T.u T.x,← add_sub_assoc,add_comm (T.h*d)]
    rw [h',he,add_sub_cancel_left]
    exact hv
  obtain ⟨hd',ha⟩ := T.test _ _ hd.1 hb hm
  have h0 : a = 0 := by
    by_contra hn
    apply T.hV
    apply (C.V.smul_mem_iff hn).mp
    have hv1 : a • T.h - b • T.x ∈ C.V := Submodule.mem_sup_right ha
    have hv2 : b • T.x ∈ C.V := Submodule.mem_sup_left (C.X.smul_mem b T.hx)
    simpa using C.V.add_mem hv1 hv2
  rwa [h0,zero_smul,zero_add]

theorem x2 : T.x*T.x ∈ C.V := by
  apply T.h_test _ (T.xQ _ T.xD.1)
  rw [mul_left_comm,mul_comm T.h T.x]
  exact T.xU _ (T.xQ _ T.hh.2)

theorem xh : T.x*T.h ∈ D C := by
  apply T.x_test _ (T.xQ _ T.hh.2)
  rw [← mul_assoc,mul_comm]
  exact UR C (T.hV_mem _ T.x2)

theorem xe_square (hs : T.x*T.x ∈ C.X) (w : J → K) (hw : w ∈ C.Q) :
    T.x*w ∈ D C := by
  apply T.x_test _ (T.xQ _ hw)
  rw [← mul_assoc]
  exact C.left (Submodule.mul_mem_mul hs hw)

theorem y_large (hs : T.x*T.x ∉ C.X) : T.y*T.y ∈ T.wide := by
  have h2 := T.x2
  unfold SingleChart.V at h2
  rw [← C.dim_plane' T.y T.hy T.hy'] at h2
  obtain ⟨a,w,hw,he⟩ := expand_one h2
  have hn : a ≠ 0 := by intro h; rw [h,zero_smul,zero_add] at he; exact hs (he.symm ▸ hw)
  have hy := T.xU _ (T.xQ _ T.yD.1)
  rw [← mul_assoc,he,add_mul,smul_mul_assoc] at hy
  have hw' : w*T.y ∈ T.wide := Submodule.mem_sup_right (C.left (Submodule.mul_mem_mul hw T.yD.1))
  exact (T.wide.smul_mem_iff hn).mp ((T.wide.add_mem_iff_left hw').mp hy)

theorem yDwide (hs : T.x*T.x ∉ C.X) (w : J → K) (hw : w ∈ D C) :
    T.y*w ∈ T.wide := by
  rw [T.D_form] at hw
  obtain ⟨a,v,hv,rfl⟩ := expand_one hw
  unfold SingleChart.V at hv
  rw [← C.dim_plane' T.y T.hy T.hy'] at hv
  obtain ⟨b,u,hu,rfl⟩ := expand_one hv
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_comm T.y T.h,mul_comm T.y u]
  exact T.wide.add_mem (T.wide.smul_mem _ (Submodule.mem_sup_right
    (C.right (Submodule.mul_mem_mul T.hh.1 T.hy)))) (T.wide.add_mem
      (T.wide.smul_mem _ (T.y_large hs)) (Submodule.mem_sup_right (C.left (Submodule.mul_mem_mul hu T.yD.1))))

theorem xy_large (hs : T.x*T.x ∉ C.X) : T.x*T.y ∈ C.V := by
  apply T.h_test _ (T.xQ _ T.yD.1)
  rw [mul_comm T.x T.y,mul_left_comm,mul_comm T.h T.x]
  exact T.yDwide hs _ T.xh

end Kernel21.D0.Tail