import R21.D0RealChart

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.SingleChart
variable {K J : Type*} [Field K] [Fintype J] (C : SingleChart K J)

theorem product_support (z : J → K) :
    {i | z i ≠ 0}.ncard ≤ finrank K (C.P * C.Q.map (LinearMap.mulLeft K z) :
        Submodule K (J → K)) := by
  classical
  rw [← full_times]
  apply Submodule.finrank_mono
  rw [Submodule.map_le_iff_le_comap, ← C.total]
  apply Submodule.mul_le.mpr
  intro a ha b hb
  change z * (a * b) ∈ C.P * C.Q.map (LinearMap.mulLeft K z)
  rw [mul_left_comm]
  exact Submodule.mul_mem_mul ha ⟨b,hb,rfl⟩

theorem product_line (z t : J → K) (hz : z ∈ C.X) (hn : z ≠ 0)
    (hp : C.P = K ∙ t ⊔ (K ∙ z ⊔ C.Y)) (h : C.Q.map (LinearMap.mulLeft K z) ≤ K ∙ z)
    (hte : t * z ∈ K ∙ z ∨ z * z ∈ K ∙ z) : False := by
  classical
  have h1 := C.product_support z
  have hsub : C.P * C.Q.map (LinearMap.mulLeft K z) ≤
      K ∙ (t * z) ⊔ (K ∙ (z * z) ⊔ K ∙ z) := by
    apply Submodule.mul_le.mpr
    intro a ha b hb
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (h hb)
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    rw [hp] at ha
    obtain ⟨d',u,hu,rfl⟩ := expand_one ha
    obtain ⟨d'',v,hv,rfl⟩ := expand_one hu
    rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc, mul_comm v z]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨d',rfl⟩, _,
      Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨d'',rfl⟩,
        _,h ⟨v,C.hYQ hv,rfl⟩,rfl⟩,rfl⟩
  have hb := ((C.short z hz hn).trans h1).trans (Submodule.finrank_mono hsub)
  have hu (v : J → K) : finrank K (K ∙ v ⊔ K ∙ z : Submodule K (J → K)) ≤ 2 := by
    have hi := one_more (K ∙ z) v
    rwa [finrank_span_singleton hn] at hi
  rcases hte with htz | hzz
  · have hl := (Submodule.span_singleton_le_iff_mem _ _).mpr htz
    rw [sup_eq_right.mpr (hl.trans le_sup_right)] at hb
    exact (by decide : ¬(3 : ℕ) ≤ 2) (hb.trans (hu _))
  · rw [sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hzz)] at hb
    exact (by decide : ¬(3 : ℕ) ≤ 2) (hb.trans (hu _))

theorem product_plane (z t y w : J → K) (hz : z ∈ C.X) (hn : z ≠ 0)
    (hp : C.P = K ∙ t ⊔ (K ∙ z ⊔ C.Y))
    (hy : y ∈ C.Y) (hy' : y ∉ K ∙ (1 : J → K))
    (hw : w ∈ C.Y) (hw' : w ≠ 0)
    (h : C.Q.map (LinearMap.mulLeft K z) = K ∙ z ⊔ K ∙ w)
    (hr : finrank K (C.Q.map (LinearMap.mulLeft K z)) = 2)
    (htz : t * z ∈ K ∙ z) : False := by
  classical
  let U := C.Q.map (LinearMap.mulLeft K z)
  have hwU : w ∈ U := by
    unfold U
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨b,hb,hbw⟩ := hwU
  change z * b = w at hbw
  have hin : ∀ i, w i ≠ 0 → z i ≠ 0 := by
    intro i hi
    rw [← hbw, Pi.mul_apply] at hi
    exact left_ne_zero_of_mul hi
  have hi := C.overlap z hz hn w hw hw' hin
  let V := K ∙ (y * w) ⊔ (K ∙ (z * z) ⊔ U)
  have hu : U ≤ V := le_sup_right.trans le_sup_right
  have ht (v : J → K) (hv : v ∈ U) : t*v ∈ U := by
    obtain ⟨v',hv',rfl⟩ := hv
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp htz
    change t * (z * v') ∈ U
    rw [← mul_assoc, ← hc, smul_mul_assoc]
    exact U.smul_mem _ ⟨v',hv',rfl⟩
  have hV : C.P * U ≤ V := by
    apply Submodule.mul_le.mpr
    intro p hp' q hq
    rw [hp] at hp'
    obtain ⟨a,p',hp'',rfl⟩ := expand_one hp'
    obtain ⟨c,p'',hp''',rfl⟩ := expand_one hp''
    obtain ⟨k,l,rfl⟩ := axis_decompose C.hY C.rY hy hy' hp'''
    rw [add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul]
    refine V.add_mem (V.smul_mem _ (hu (ht q hq))) (V.add_mem (V.smul_mem c ?_)
      (V.add_mem (V.smul_mem k ?_) (V.smul_mem l (hu hq))))
    · rw [show U = K ∙ z ⊔ K ∙ w from h] at hq
      obtain ⟨a',p',hp',rfl⟩ := expand_one hq
      obtain ⟨b',rfl⟩ := Submodule.mem_span_singleton.mp hp'
      rw [mul_add, mul_smul_comm, mul_smul_comm]
      exact V.add_mem (V.smul_mem _ (Submodule.mem_sup_right
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))))
        (V.smul_mem _ (hu ⟨w,C.hYQ hw,rfl⟩))
    · rw [show U = K ∙ z ⊔ K ∙ w from h] at hq
      obtain ⟨a',p',hp',rfl⟩ := expand_one hq
      obtain ⟨b',rfl⟩ := Submodule.mem_span_singleton.mp hp'
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_comm y z]
      exact V.add_mem (V.smul_mem _ (hu ⟨y,C.hYQ hy,rfl⟩))
        (V.smul_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have hl := (hi.trans (C.product_support z)).trans ((Submodule.finrank_mono hV).trans (one_more _ _))
  have h2 := one_more U (z*z)
  rw [hr] at hl
  change finrank K U = 2 at hr
  rw [hr] at h2
  exact (by decide : ¬(3 + 2 : ℕ) ≤ 1 + (1 + 2)) (hl.trans (Nat.add_le_add_left h2 1))

end Kernel21.D0.SingleChart