import R21.D0A21

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem not210 (hYP : C.Y ≤ C.P) (x y : J → K) (hx : x ∈ C.X)
    (hx' : x ∉ C.Y) (hy : y ∈ C.Y) (hy' : y ∉ C.X) (hxQ : x ∈ C.Q) : False := by
  classical
  obtain ⟨t,ht,ht',_⟩ := C.shared_tail hYP x hx hx' hxQ
  obtain ⟨hsq,hxy,hst⟩ := C.shared_transfer hYP x y hx hx' hy hy' hxQ
  obtain ⟨a,w,hw,he⟩ := expand_one hxy
  have hn : y ∉ K ∙ (1 : J → K) :=
    fun h => hy' ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hX h)
  obtain ⟨b,c,rfl'⟩ := axis_decompose C.hY C.rY hy hn hw
  let z := x - b • (1 : J → K)
  have hz : z ∈ C.X := C.X.sub_mem hx (C.X.smul_mem _ C.hX)
  have hz' : z ∉ C.Y := by
    intro h
    exact hx' (by simpa [z] using C.Y.add_mem h (C.Y.smul_mem b C.hY))
  have h0 : z ≠ 0 := by intro h; apply hz'; rw [h]; exact C.Y.zero_mem
  have h1 : z ∉ K ∙ (1 : J → K) :=
    fun h => hz' ((Submodule.span_singleton_le_iff_mem _ _).mpr C.hY h)
  have hzy : z*y = a • x + c • (1 : J → K) := by
    unfold z
    rw [sub_mul,smul_mul_assoc,one_mul,he,rfl',add_sub_assoc,add_sub_cancel_left]
  have hmul (u) (hu : u ∈ C.Q) : z*u ∈ C.Q := by
    unfold z
    rw [sub_mul,smul_mul_assoc,one_mul]
    exact C.Q.sub_mem (hst _ hu) (C.Q.smul_mem _ hu)
  have test (u) (hu : u ∈ C.Q) (h : y*u ∈ C.Q) : u ∈ C.P := by
    have hs := C.two_rows hYP y t hy hy' ht (by rw [C.dim_plane' y hy hy']; exact ht')
      u 0 hu C.Q.zero_mem (by rw [mul_zero,add_zero]; exact C.qR h)
    exact hs.1
  have hintro (u) (hu : u ∈ C.Q) : z*u ∈ C.P := by
    apply test _ (hmul _ hu)
    rw [← mul_assoc,mul_comm y z,hzy,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
    exact C.Q.add_mem (C.Q.smul_mem _ (hst _ hu)) (C.Q.smul_mem _ hu)
  have hzero : ∃ i, z i = 0 := by
    by_contra! h
    have hi : Function.Injective (LinearMap.mulLeft K z) := by
      intro u v h'
      funext i
      exact mul_left_cancel₀ (h i) (congrFun h' i)
    have hl : C.Q.map (LinearMap.mulLeft K z) ≤ C.P := by
      rintro _ ⟨u,hu,rfl⟩
      exact hintro u hu
    have hh := (Submodule.equivMapOfInjective _ hi C.Q).finrank_eq
    have hb := Submodule.finrank_mono hl
    rw [← hh,C.rP,C.rQ] at hb
    omega
  obtain ⟨i,hi⟩ := hzero
  have cut (v) (hv : v ∈ C.X) (hi' : v i = 0) : v ∈ K ∙ z := by
    obtain ⟨r,s,hs⟩ := axis_decompose C.hX C.rX hz h1 hv
    rw [hs,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hi,smul_zero,zero_add,Pi.one_apply,
      smul_eq_mul,mul_one] at hi'
    rw [hs,hi',zero_smul,add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hzz : z*z ∈ K ∙ z := by
    apply cut
    · unfold z
      rw [sub_mul,mul_sub,smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
      exact C.X.sub_mem (C.X.sub_mem hsq (C.X.smul_mem _ hx)) (C.X.smul_mem _ hz)
    · rw [Pi.mul_apply,hi,zero_mul]
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hzz
  have hk0 : k ≠ 0 := by
    intro h
    apply h0
    rw [h,zero_smul] at hk
    ext j
    have h' := congrFun hk j
    rw [Pi.mul_apply,Pi.zero_apply] at h'
    exact (mul_eq_zero.mp h'.symm).elim id id
  have hle : C.Q.map (LinearMap.mulLeft K z) ≤ K ∙ z := by
    rintro _ ⟨u,hu,rfl⟩
    change z*u ∈ K ∙ z
    have hl : z*u ∈ K ∙ x ⊔ C.Y := by
      rw [C.basis_x x hx hx' hYP hxQ]
      exact ⟨hintro _ hu,hmul _ hu⟩
    obtain ⟨r,w',hw',hr⟩ := expand_one hl
    obtain ⟨s,d,hd⟩ := axis_decompose C.hY C.rY hy hn hw'
    have hy0 : z*y ∈ K ∙ z := cut (z*y) (by
      rw [hzy]
      exact C.X.add_mem (C.X.smul_mem _ hx) (C.X.smul_mem _ C.hX)) (by rw [Pi.mul_apply,hi,zero_mul])
    have hx0 : z*x ∈ K ∙ z := cut (z*x) (by
      unfold z
      rw [sub_mul,smul_mul_assoc,one_mul]
      exact C.X.sub_mem hsq (C.X.smul_mem _ hx)) (by rw [Pi.mul_apply,hi,zero_mul])
    apply ((K ∙ z).smul_mem_iff hk0).mp
    rw [← smul_mul_assoc,hk,mul_assoc,hr,hd,mul_add,mul_add,
      mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_one]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx0)
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hy0) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  exact C.product_line z t hz h0 (C.tail_basis hYP z hz hz' t ht ht') hle (Or.inr hzz)

theorem no_Y_in_P : ¬ C.Y ≤ C.P := by
  intro h
  obtain ⟨x,hx,hx',y,hy,hy'⟩ := C.axes
  by_cases hq : x ∈ C.Q
  · exact C.not210 h x y hx hx' hy hy' hq
  · exact C.not201 h x y hx hx' hy hy' hq

end Kernel21.D0.SingleChart