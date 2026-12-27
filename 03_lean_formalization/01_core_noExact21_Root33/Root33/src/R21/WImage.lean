import R21.WFamily
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η}

theorem spanCost (d : Full K) (I : Set (Fin 21)) : finrank K (vs d I) ≤ I.ncard :=
  (show finrank K (vs d I) ≤ (d.V '' I).ncard by
    simpa only [Set.toFinset_card,Set.fintypeCard_eq_ncard] using
      (finrank_span_le_card (R := K) (d.V '' I))).trans Set.ncard_image_le

theorem in_vs (d : Full K) (I : Set (Fin 21)) (v : Word K) (hv : v ∈ Frame.sel I) :
    Frame.readV d v ∈ vs d I := by
  rw [Frame.readV,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro i _
  by_cases h : i ∈ I
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
  · rw [hv i h,zero_smul]
    exact Submodule.zero_mem _

namespace OneCase
variable (p : OneCase f)

noncomputable def fixup (v : Word K) := Frame.readV d (coordinateProjection K p.O (v*f.x))

theorem fix_mem (v : Word K) : p.fixup v ∈ vs d p.O := by
  apply in_vs
  intro j hj
  simp [coordinateProjection_apply,hj]

theorem image [IsAlgClosed K] {v : Word K} {a : K} (hr : p.Root a v) (y : Col K) :
    vecMulVec y (f.row v) - p.rho y • p.fixup v ∈ vs d (p.group a) := by
  rw [← f.moment_read _ (stay (stay hr.1)),fixup,← map_smul,← map_sub]
  apply in_vs
  intro j hj
  by_cases ho : j ∈ p.O
  · simp [coordinateProjection_apply,ho,p.shared j ho,mul_comm]
  have hv : v j = 0 := by
    by_contra hv
    have hJ : j ∈ f.J := by by_contra hn;exact hv (f.onS v hr.1 j hn)
    exact hj ⟨⟨hJ,ho⟩,hr.2 j ⟨hJ,ho⟩ hv⟩
  simp [coordinateProjection_apply,ho,hv]

theorem row_nz [IsAlgClosed K] {v : Word K} {a : K} (hr : p.Root a v) (hn : v ≠ 0) :
    f.row v ≠ 0 := by
  intro hz
  obtain ⟨c,hc⟩ := p.root_rel hr
  have hw : f.row p.w.val = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp p.hw)
  have ht : v ∈ f.K₁ := (f.pair_iff v).mpr
    ⟨stay hr.1,hz,by rw [hc,map_add,map_smul,map_smul,hz,hw,smul_zero,smul_zero,zero_add]⟩
  have hp : p.w.val ∈ f.K₁ := ⟨p.w,p.hw,rfl⟩
  have hne : p.w.val ≠ 0 := fun e => p.hn (Subtype.ext e)
  have hl : K ∙ p.w.val ≤ f.K₁ := by rw [Submodule.span_singleton_le_iff_mem];exact hp
  have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [p.one,finrank_span_singleton hne])
  rw [← he] at ht
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ht
  exact hn (p.kill _ hr.1 (by
    intro j hj
    have hz' : p.w.val j = 0 := by by_contra e;exact hj.2 e
    simp [hz']))

theorem full_image {v : Word K} {a : K} (hr : p.Root a v) (he : v * f.t = a • v) (y : Col K) :
    vecMulVec y (f.row v) ∈ vs d (p.cell a) := by
  rw [← f.moment_read _ (stay (stay hr.1))]
  apply in_vs
  intro j hj
  have hv : v j = 0 := by
    by_contra hv
    have hm : j ∈ f.J := by by_contra hn;exact hv (f.onS v hr.1 j hn)
    apply hj
    refine ⟨hm,?_⟩
    have hh : v j * f.t j = a * v j := congrFun he j
    rw [mul_comm] at hh
    exact mul_right_cancel₀ hv hh
  simp [hv]

end OneCase
end R21.W
