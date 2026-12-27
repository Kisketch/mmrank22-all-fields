import R21.D0Plain

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem VW_mul (a : J → K) (ha : a ∈ C.V) (b : J → K) (hb : b ∈ C.W) :
    a*b ∈ C.R := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul,mul_comm v]
  exact C.R.add_mem (C.left (Submodule.mul_mem_mul hu hb.2))
    (C.right (Submodule.mul_mem_mul hb.1 hv))

theorem W_detect (hn : ¬ C.X ≤ C.Q) {h z : J → K} (hh : h ∈ C.W)
    (hh' : h ∉ K ∙ (1 : J → K)) (hz : z ∈ C.R) (hp : h * z ∈ C.R) : z ∈ C.V := by
  obtain ⟨k,hk,hk',he,_⟩ := C.W_basis hn h hh hh'
  rw [C.sum_XQ hn] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  have h1 : h * u ∈ C.R := by rw [mul_comm]; exact C.left (Submodule.mul_mem_mul hu hh.2)
  rw [mul_add,C.R.add_mem_iff_right h1] at hp
  obtain ⟨c,hc,hc'⟩ := C.W_kernel h k hh hk hk' he v 0 hv C.Q.zero_mem (by simpa using hp)
  rw [zero_add] at hc'
  have h0 : c = 0 := by
    by_contra hne
    have hy := (C.Y.smul_mem_iff hne).mp hc'
    exact hh' (axis_line C.Y C.P C.rY C.hY (C.hXP C.hX) C.no_Y_in_P h hy hh.1)
  rw [h0,zero_smul,sub_zero] at hc
  exact Submodule.mem_sup.mpr ⟨u,hu,v,hc,rfl⟩

theorem scalar_shift (hn : ¬ C.X ≤ C.Q)
    (v : J → K) (hv : v ∈ C.V) (hvu : ∀ h ∈ C.W, v*h ∈ C.U) :
    ∃ c : K, ∀ z ∈ C.W, (v - c • (1 : J → K))*z ∈ C.V := by
  classical
  obtain ⟨h,hh,hh'⟩ := outside_line C.W C.inter
  obtain ⟨k,hk,hk',he,hb⟩ := C.W_basis hn h hh hh'
  have h1 := hvu h hh
  have h2 := hvu k hk
  rw [C.sum_VW hn] at h1 h2
  obtain ⟨a,ha,b,hb',hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨d,hd,f,hf,hdf⟩ := Submodule.mem_sup.mp h2
  have hp : h * f + k * (-b) ∈ C.R := by
    have hid : h * f + k * (-b) = a*k - d*h := by
      rw [show f = v*k-d from by rw [← hdf,add_sub_cancel_left],
        show b = v*h-a from by rw [← hab,add_sub_cancel_left]]
      simp only [mul_neg]
      ring
    rw [hid]
    exact C.R.sub_mem (C.VW_mul a ha k hk) (C.VW_mul d hd h hh)
  obtain ⟨c,hc,hc'⟩ := C.W_kernel h k hh hk hk' he f (-b) hf.2 (C.Q.neg_mem hb'.2) hp
  let w := v - c • (1 : J → K)
  have hw : w ∈ C.V := C.V.sub_mem hv (C.V.smul_mem _ C.oneV)
  have hwh : w * h ∈ C.V := by
    have h3 : b - c • h ∈ C.Y := by
      rw [neg_add_eq_sub] at hc'
      simpa using C.Y.neg_mem hc'
    unfold w
    rw [sub_mul,smul_mul_assoc,one_mul,← hab,add_sub_assoc]
    exact C.V.add_mem ha (Submodule.mem_sup_right h3)
  have hwk : w * k ∈ C.V := by
    unfold w
    rw [sub_mul,smul_mul_assoc,one_mul,← hdf,add_sub_assoc]
    exact C.V.add_mem hd (Submodule.mem_sup_right hc)
  refine ⟨c, ?_⟩
  intro z hz
  rw [← hb] at hz
  obtain ⟨α,u,hu,rfl⟩ := expand_one hz
  obtain ⟨β,r,hr,rfl⟩ := expand_one hu
  obtain ⟨γ,rfl⟩ := Submodule.mem_span_singleton.mp hr
  change w * _ ∈ C.V
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one]
  exact C.V.add_mem (C.V.smul_mem _ hwk) (C.V.add_mem (C.V.smul_mem _ hwh) (C.V.smul_mem _ hw))

end Kernel21.D0.SingleChart