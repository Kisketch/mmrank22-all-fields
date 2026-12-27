import R21.D0DoubleQ

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem marked_X (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (hY : p.ZY.ncard = 4) (x : Vec K) (hx : p.seesX x) :
    ∃ u : Vec K, u ∉ K ∙ p.a ∧ (∀ i ∉ p.joint, p.readU p.q u i = 0) ∧
      p.normX x (p.readU p.q u) ∉ K ∙ (1 : p.joint → K) := by
  classical
  have hc := p.single_add
  rw [hd, ← p.count_Y,hY] at hc
  have hs : p.singleX.ncard = 1 := by omega
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hs
  obtain ⟨u,hu,hui⟩ := p.direction_away i
  have hz (j : p.J) (h : j ∉ p.joint) : p.readU p.q u j = 0 := by
    by_contra hn
    have h' : j ∈ p.singleX := ⟨⟨_,hn⟩, fun h' => h ⟨⟨_,hn⟩,h'⟩⟩
    rw [hi, Set.mem_singleton_iff] at h'
    exact hn (h'.symm ▸ hui)
  refine ⟨u,hu,hz,?_⟩
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have hk : u - c • x ∈ K ∙ p.a := by
      apply p.X_joint_kernel len allY hd
      intro j hj'
      have hh := congrFun hc ⟨j,hj'⟩
      change c * 1 = p.readU p.q u j / p.readU p.q x j at hh
      rw [mul_one] at hh
      change p.readULin p.q (u - c • x) j = 0
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      exact sub_eq_zero.mpr ((div_eq_iff (hx _ hj'.1)).mp hh.symm)
    rw [← p.kerX len,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero] at hk
    have h0 : c = 0 := by
      have h := congrFun hk i
      rw [Pi.smul_apply,smul_eq_mul] at h
      have ha : i ∈ p.singleX := by rw [hi]; exact Set.mem_singleton _
      exact (mul_eq_zero.mp (h.symm.trans hui)).resolve_right (hx _ ha.1)
    rw [h0,zero_smul] at hk
    exact hu (by rw [← p.kerX len, LinearMap.mem_ker]; exact hk)

theorem marked_Y (len : Fintype.card I = 21) (allY : EveryY K I)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 4) (y : Vec K) (hy : p.sees y) :
    ∃ v : Vec K, v ∉ K ∙ p.z ∧ (∀ i ∉ p.joint, p.readV p.r v i = 0) ∧
      p.normY y (p.readV p.r v) ∉ K ∙ (1 : p.joint → K) := by
  classical
  have hd' : p.swap.dark.ncard = 3 := by
    rw [← p.swap.count_dark,p.swap_X,p.swap_Y,Set.inter_comm,p.count_dark,hd]
  have hy' : p.swap.seesX y := by
    rintro i ⟨v,hv⟩
    change p.swap.readU p.r v i ≠ 0 at hv
    change p.swap.readU p.r y i ≠ 0
    rw [← p.flip_V] at hv ⊢
    exact hy (p.fromSwap i) ⟨v,hv⟩
  obtain ⟨v,hv,h0,hv'⟩ := p.swap.marked_X len allY hd' (by rw [p.swap_Y,hX]) y hy'
  refine ⟨v,hv,?_,?_⟩
  · intro i hi
    let j : p.swap.J := ⟨i.val,p.swap_J.symm ▸ i.property⟩
    have hnj : j ∉ p.swap.joint := by
      rintro ⟨⟨q,hq⟩,⟨t,ht⟩⟩
      change trace ((d.V i.val)ᵀ * vecMulVec p.r q) ≠ 0 at hq
      change trace ((d.U i.val)ᵀ * vecMulVec t p.q) ≠ 0 at ht
      rw [trace_flip] at hq ht
      exact hi ⟨⟨t,ht⟩,⟨q,hq⟩⟩
    have h := h0 j hnj
    change trace ((d.V i.val)ᵀ * vecMulVec p.r v) = 0 at h
    rw [trace_flip] at h
    exact h
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    apply hv'
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,?_⟩
    funext i
    obtain ⟨⟨q,hq⟩,⟨t,ht⟩⟩ := i.property
    change trace ((d.V i.val.val)ᵀ * vecMulVec p.r q) ≠ 0 at hq
    change trace ((d.U i.val.val)ᵀ * vecMulVec t p.q) ≠ 0 at ht
    rw [trace_flip] at hq ht
    let j : p.joint := ⟨p.fromSwap i.val, ⟨t,ht⟩,⟨q,hq⟩⟩
    change c * 1 = trace ((d.V i.val.val)ᵀ * vecMulVec p.r v) /
      trace ((d.V i.val.val)ᵀ * vecMulVec p.r y)
    rw [trace_flip,trace_flip]
    exact congrFun hc j

theorem X_size_lower (s : Set p.J) (u : Vec K) (hu : u ∉ K ∙ p.a)
    (hs : ∀ i, p.readU p.q u i ≠ 0 → i ∈ s) : 3 ≤ finrank K (p.image s) := by
  classical
  let S := p.fromSwap ⁻¹' s
  have hsub : p.swap.image S ≤
      (p.image s).map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
    rintro _ ⟨w, hw, rfl⟩
    change (∑ i : p.swap.J, w i • (d.W i.val)ᵀ) ∈ _
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · exact Submodule.smul_mem _ _ ⟨_, p.memImage s (p.fromSwap i) hi, rfl⟩
    · rw [(mem_coordinateSection.mp hw).2 i hi, zero_smul]
      exact Submodule.zero_mem _
  have hm := Submodule.finrank_mono hsub
  rw [LinearEquiv.finrank_map_eq] at hm
  refine (p.swap.image_lower S u hu ?_).trans hm
  intro i hi
  change trace ((d.U i.val)ᵀ * vecMulVec u p.q) ≠ 0 at hi
  rw [trace_flip] at hi
  exact hs (p.fromSwap i) hi

end Kernel21.D0.Pair