import R21.D0Comparison

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem stable_lift (L : Submodule K (J → K)) (z u : J → K)
    (h : ∀ w ∈ L, z*w ∈ L) (hu : z*u ∈ L) :
    ∃ w ∈ L, z * w = z * u := by
  classical
  let f := LinearMap.mulLeft K z
  let A := L.map f
  have hi : Function.Injective (f.domRestrict A) := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases hj : z j = 0
    · have hv (v : A) : v.val j = 0 := by
        obtain ⟨w,_,hw⟩ := v.property
        rw [← hw]
        exact mul_eq_zero_of_left hj (w j)
      rw [hv x,hv y]
    exact mul_left_cancel₀ hj (congrFun he j)
  have hle : A.map f ≤ A := by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,h v hv,rfl⟩
  have he : A.map f = A := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hi])
  obtain ⟨w,hw,he'⟩ := (show f (z*u) ∈ A.map f from he.ge ⟨_,hu,rfl⟩)
  obtain ⟨a,ha,hwa⟩ := hw
  refine ⟨a,ha,?_⟩
  change f a = z*u
  rw [hwa]
  funext i
  by_cases h0 : z i = 0
  · rw [← hwa]
    change z i * a i = z i * u i
    rw [h0, zero_mul,zero_mul]
  exact mul_left_cancel₀ h0 (congrFun he' i)

theorem rank_step (A B : Submodule K (J → K)) (h : A ≤ B)
    (f : (J → K) →ₗ[K] (J → K)) :
    finrank K (B.map f) + finrank K A ≤ finrank K B + finrank K (A.map f) := by
  have hh := finrank_range_add_le_of_injective (f.domRestrict B) (Submodule.inclusion h)
    (Submodule.inclusion_injective h)
  have he : (f.domRestrict B).comp (Submodule.inclusion h) = f.domRestrict A := rfl
  rwa [he, LinearMap.range_domRestrict,LinearMap.range_domRestrict] at hh

namespace Tail
variable {C : SingleChart K J} (T : Tail C)

theorem yu : ∃ k : K, (T.y - k • (1 : J → K))*T.u ∈ D C := by
  have hm : T.y*T.u ∈ C.U := by rw [mul_comm]; exact T.PY (Submodule.mul_mem_mul T.hu T.hy)
  rw [T.U_form] at hm
  obtain ⟨c,w,hw,he⟩ := expand_one hm
  exact ⟨c,by rw [sub_mul,smul_mul_assoc,one_mul,he,add_sub_cancel_left]; exact hw⟩

theorem yu_rank (k : K) (hz : (T.y - k • (1 : J → K))*T.u ∈ D C)
    (hl : ∀ w ∈ D C, (T.y - k • (1 : J → K))*w ∈ K ∙ (T.y - k • (1 : J → K))) :
    False := by
  classical
  let z := T.y - k • (1 : J → K)
  have hn : z ≠ 0 := by
    intro h
    apply T.hy'
    rw [show T.y = k • (1 : J → K) from sub_eq_zero.mp h]
    exact C.X.smul_mem _ C.hX
  have hzy : z ∈ C.Y := C.Y.sub_mem T.hy (C.Y.smul_mem _ C.hY)
  have hzd : z ∈ D C := ⟨C.hYQ hzy,Submodule.mem_sup_right hzy⟩
  have hs (w) (hw : w ∈ D C) : z*w ∈ D C :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hzd (hl _ hw)
  obtain ⟨w,hw,he⟩ := stable_lift (D C) z T.u hs hz
  have hu : z*T.u ∈ K ∙ z := he ▸ (show z*w ∈ K ∙ z from hl _ hw)
  have hp (u) (h : u ∈ C.P) : z*u ∈ K ∙ z := by
    have hm : u ∈ C.U := Submodule.mem_sup_left h
    rw [T.U_form] at hm
    obtain ⟨a,v,hv,rfl⟩ := expand_one hm
    rw [mul_add,mul_smul_comm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (hl v hv)
  let f := LinearMap.mulLeft K z
  have hle : (D C).map f ≤ K ∙ z := by rintro _ ⟨v,hv,rfl⟩; exact hl _ hv
  have hi := Submodule.finrank_mono hle
  rw [finrank_span_singleton hn] at hi
  have ht := rank_step (D C) C.Q inf_le_left f
  rw [C.rQ,T.D_dim] at ht
  have ht' : (⊤ : Submodule K (J → K)).map f ≤ C.Q.map f := by
    rw [Submodule.map_le_iff_le_comap, ← C.total]
    apply Submodule.mul_le.mpr
    intro a ha b hb
    change z*(a*b) ∈ C.Q.map f
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hp a ha)
    rw [← mul_assoc, ← hc, smul_mul_assoc]
    exact Submodule.smul_mem _ _ ⟨b,hb,rfl⟩
  have hn' := Submodule.finrank_mono ht'
  rw [show f = LinearMap.mulLeft K z from rfl, full_times] at hn'
  have hsup := T.supportY z hzy hn
  have hq : finrank K (C.Q.map f) ≤ 2 := by omega
  exact (by decide : ¬ (4 : ℕ) ≤ 2) (hsup.trans (hn'.trans hq))

end Tail
end Kernel21.D0