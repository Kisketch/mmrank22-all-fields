import R21.D0Little

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem rest_X (cap : WPlanes d) (u : Vec K) (hu : u ∉ K ∙ p.a)
    (s : Set p.J) (hs : ∀ i, p.readU p.q u i ≠ 0 → i ∈ s)
    (hr : finrank K (p.image s) ≤ 3) : s.ncard ≤ 4 := by
  classical
  let S := p.fromSwap ⁻¹' s
  have hc : Subtype.val '' S = Subtype.val '' s := by
    ext i
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨p.fromSwap j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, p.swap_J.symm ▸ j.property⟩, hj, rfl⟩
  have hcnt := congrArg Set.ncard hc
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective] at hcnt
  have hcap : WPlanes d.rotate.reflect := by
    intro P hp
    change {i | (d.W i)ᵀ ∈ matricesInto P}.ncard ≤ 7 ∧
      {i | ((d.W i)ᵀ)ᵀ ∈ matricesInto P}.ncard ≤ 7
    simpa only [transpose_transpose] using (cap P hp).symm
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
  rw [← hcnt]
  apply p.swap.rest_small hcap u hu S _ (hm.trans hr)
  intro i hi
  change trace ((d.U i.val)ᵀ * vecMulVec u p.q) ≠ 0 at hi
  rw [trace_flip] at hi
  exact hs (p.fromSwap i) hi

end Kernel21.D0.Pair