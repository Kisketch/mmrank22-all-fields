import R21.D0NoX
import R21.D0MakeTail

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

namespace Tail
variable {C : SingleChart K J} (T : Tail C)

theorem x_restricted :
    C.Q.map (LinearMap.mulLeft K T.x) ≤ K ∙ T.x ⊔ K ∙ (T.x*T.y) := by
  obtain ⟨hh,k,hk,he⟩ := T.multiples
  let A : Submodule K (J → K) := K ∙ T.x ⊔ K ∙ (T.x*T.y)
  have hx : T.x ∈ A := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hxy : T.x*T.y ∈ A := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hD' (v) (hv : v ∈ D C) : T.x*v ∈ A := by
    obtain ⟨a,b,c,d,rfl⟩ := T.spanD hv
    rw [mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm,
      mul_one,he]
    exact A.add_mem (A.smul_mem _ (Submodule.mem_sup_left hh))
      (A.add_mem (A.smul_mem _ (A.smul_mem _ hx)) (A.add_mem (A.smul_mem _ hxy) (A.smul_mem _ hx)))
  rintro _ ⟨v,hv,rfl⟩
  have h := hD' _ (T.xe_square T.x2X v hv)
  rw [← mul_assoc,he,smul_mul_assoc] at h
  exact (A.smul_mem_iff hk).mp h

theorem low_rank :
    finrank K (C.U.map (LinearMap.mulLeft K T.x)) ≤ 3 := by
  classical
  let f := LinearMap.mulLeft K T.x
  let A : Submodule K (J → K) := K ∙ T.x ⊔ K ∙ (T.x*T.y)
  have hl : C.U.map f ≤ K ∙ (T.x*T.u) ⊔ A := by
    rintro _ ⟨w,hw,rfl⟩
    rw [T.U_form] at hw
    obtain ⟨c,d,hd,rfl⟩ := expand_one hw
    change T.x * (c • T.u + d) ∈ K ∙ (T.x*T.u) ⊔ A
    rw [mul_add,mul_smul_comm]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,
      _, T.x_restricted ⟨d,hd.1,rfl⟩,rfl⟩
  have h0 : T.x ≠ 0 := by intro h; exact T.hx' (by rw [h]; exact Submodule.zero_mem _)
  have ha : finrank K A ≤ 2 := by
    unfold A
    rw [sup_comm]
    have h := one_more (K ∙ T.x) (T.x*T.y)
    rwa [finrank_span_singleton h0] at h
  exact (Submodule.finrank_mono hl).trans ((one_more _ _).trans (Nat.add_le_add_left ha 1))

theorem impossible (T : Tail C) : False := by
  classical
  let f := LinearMap.mulLeft K T.x
  have hl : (⊤ : Submodule K (J → K)).map f ≤ C.U.map f := by
    rw [Submodule.map_le_iff_le_comap, ← C.total]
    apply Submodule.mul_le.mpr
    intro w hw v hv
    have h : T.x*v ∈ K ∙ T.x ⊔ K ∙ (T.x*T.y) := T.x_restricted ⟨v,hv,rfl⟩
    obtain ⟨a,z,hz,he⟩ := expand_one h
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    change T.x*(w*v) ∈ C.U.map f
    refine ⟨a • w + b • (w*T.y), C.U.add_mem (C.U.smul_mem _ (Submodule.mem_sup_left hw))
      (C.U.smul_mem _ (T.PY (Submodule.mul_mem_mul hw T.hy))), ?_⟩
    change T.x * (a • w + b • (w*T.y)) = _
    rw [mul_left_comm T.x w v,he,mul_add,mul_add,mul_smul_comm,mul_smul_comm,
      mul_smul_comm,mul_smul_comm,mul_comm T.x w,mul_left_comm T.x w T.y]
  have hh := (Submodule.finrank_mono hl).trans T.low_rank
  change finrank K ((⊤ : Submodule K (J → K)).map (LinearMap.mulLeft K T.x)) ≤ 3 at hh
  rw [full_times] at hh
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (T.supportX.trans hh)

end Tail

namespace Pair
variable {I : Type*} [Fintype I] {d : Alg K I} (p : Pair d)

theorem single_impossible [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4) :
    False := by
  classical
  obtain ⟨e⟩ := p.frame_exists
  obtain ⟨y,hy⟩ := p.sees_exists
  obtain ⟨x,hx,hm⟩ := p.single_has_D4 e len allY cap hd hX hY y hy
  obtain ⟨T⟩ := p.realize_tail e len allY cap hd hX hY x y hx hy hm
  exact T.impossible

theorem single_transfer (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I)
    (hd : (p.ZX ∩ p.ZY).ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4) :
    False := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let r := p.extend (algebraMap K (RatFunc K))
  apply r.single_impossible len allY (cap _)
  · rw [← r.count_dark]
    unfold r
    rw [p.lift_X,p.lift_Y,hd]
  · unfold r
    rw [p.lift_X,hX]
  · unfold r
    rw [p.lift_Y,hY]

theorem single_transfer_dual (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I)
    (hd : (p.ZX ∩ p.ZY).ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 3) :
    False := by
  apply p.swap.single_transfer len cap allY
  · rw [p.swap_X,p.swap_Y,Set.inter_comm,hd]
  · rw [p.swap_X,hY]
  · rw [p.swap_Y,hX]

end Pair
end Kernel21.D0