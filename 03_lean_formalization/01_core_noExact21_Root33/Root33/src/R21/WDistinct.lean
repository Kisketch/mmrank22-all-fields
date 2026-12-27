import R21.WBand
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η} {a : K} {v w : Word K}
namespace OneCase
variable (p : OneCase f)

theorem node_unique [IsAlgClosed K] (hv : p.Root a v) (hw : p.Root a w) (hn : v ≠ 0) :
    w ∈ K ∙ v := by
  by_contra hi
  have ht : f.row w ∉ K ∙ f.row v := by
    intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have hz : p.Root a (w - c • v) := by
      refine ⟨f.S.sub_mem hw.1 (f.S.smul_mem _ hv.1),?_⟩
      intro j hj hne
      by_cases he : w j = 0
      · exact hv.2 j hj (by intro h;exact hne (by simp [h,he]))
      · exact hw.2 j hj he
    have h0 : w - c • v ≠ 0 := fun e => hi (Submodule.mem_span_singleton.mpr
      ⟨c,(sub_eq_zero.mp e).symm⟩)
    exact p.row_nz hz h0 (by rw [map_sub,map_smul,hc,sub_self])
  obtain ⟨b,hb⟩ := p.root_rel hv
  obtain ⟨c,hc⟩ := p.root_rel hw
  by_cases ha : ∃ j ∈ p.O, f.t j = a
  · obtain ⟨j,hj,hja⟩ := ha
    have zero (u : Word K) (k : K) (hk : u * f.t = a • u + k • p.w.val) : k = 0 := by
      have he : u j * f.t j = a * u j + k * p.w.val j := congrFun hk j
      rw [hja,mul_comm] at he
      have hz : k * p.w.val j = 0 := by linear_combination -he
      exact (mul_eq_zero.mp hz).resolve_right hj
    rw [zero _ _ hb,zero_smul,add_zero] at hb
    rw [zero _ _ hc,zero_smul,add_zero] at hc
    have h1 : band (f.row v) ≤ vs d (p.cell a) := by
      rintro _ ⟨y,rfl⟩
      exact p.full_image hv hb y
    have h2 : band (f.row w) ≤ vs d (p.cell a) := by
      rintro _ ⟨y,rfl⟩
      exact p.full_image hw hc y
    have hl := (band_six (p.row_nz hv hn) ht _ h1 h2).trans ((spanCost _ _).trans (p.cell_four a))
    omega
  · let R : Word K := fun j => p.w.val j / (f.t j - a)
    have all (u : Word K) (k : K) (hk : u * f.t = a • u + k • p.w.val) :
        p.fixup u = k • p.fixup R := by
      rw [fixup,fixup,← map_smul]
      apply congrArg (Frame.readV d)
      funext j
      rw [coordinateProjection_apply,Pi.smul_apply,coordinateProjection_apply]
      by_cases hj : j ∈ p.O
      · have hd : f.t j - a ≠ 0 := sub_ne_zero.mpr (fun h => ha ⟨j,hj,h⟩)
        have he : u j * f.t j = a * u j + k * p.w.val j := congrFun hk j
        have hm : u j = k * R j := by
          unfold R
          rw [← mul_div_assoc,eq_div_iff hd]
          linear_combination he
        rw [Set.indicator_of_mem hj,Set.indicator_of_mem hj,Pi.mul_apply,Pi.mul_apply,hm,smul_eq_mul,
          mul_assoc]
      · simp [hj]
    let F := vs d (p.group a) ⊔ K ∙ p.fixup R
    have contain (u : Word K) (k : K) (hu : p.Root a u)
        (hk : u * f.t = a • u + k • p.w.val) : band (f.row u) ≤ F := by
      refine (p.corrected hu).trans (sup_le_sup le_rfl ?_)
      rw [Submodule.span_singleton_le_iff_mem,all _ _ hk]
      exact Submodule.mem_span_singleton.mpr ⟨k,rfl⟩
    have hl := band_six (p.row_nz hv hn) ht F (contain _ _ hv hb) (contain _ _ hw hc)
    have hu := (hl.trans (add_rank _ _)).trans
      (Nat.add_le_add_right ((spanCost _ _).trans (p.group_four a)) 1)
    omega

end OneCase
end R21.W
