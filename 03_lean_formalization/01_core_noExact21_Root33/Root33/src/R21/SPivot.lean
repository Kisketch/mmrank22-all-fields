import R21.STwoDim

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2.Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W}
  (f : Frame d)

theorem mul_commute (y z : Vec K) (k : d.J → K) :
    f.mult f.l y (f.mult f.l z k) = f.mult f.l z (f.mult f.l y k) := by
  funext j
  simp only [mult,evalD, LinearMap.coe_mk, AddHom.coe_mk, Split.diag]
  ring

theorem local_mem (i : d.J) (k : d.J → K) (hb : B d k = 0)
    (hs : k ∈ supportedOn (f.g i)) : k ∈ f.D i := by
  unfold D N g
  rw [joint_block_eq_ker_block]
  exact ⟨hb,hs⟩

theorem pivot [Infinite K] (i : d.J) (u v : Vec K)
    (hu : f.P u ≠ 0) (hv : f.Q v ≠ 0) (hp : f.P u ∈ f.D i) (hq : f.Q v ∈ f.D i)
    (h2 : finrank K (f.D i) = 2) (y : Vec K) :
    f.mult f.l y (f.Q v) ∈ K ∙ f.Q v := by
  have hz (z) := f.cancel_q i u hu hp v hq z
  have hm (z) := f.local_mem i _ (hz z) (f.mul_mem i _ _ _ hq.2)
  by_contra hn
  have hl : (K ∙ f.Q v) ≤ f.D i := (Submodule.span_singleton_le_iff_mem _ _).mpr hq
  obtain ⟨k,c,hk,he⟩ := one_more _ _ hl (by rw [finrank_span_singleton hv,h2];decide)
    _ (hm y) hn _ hp
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hk
  let G := (B d).comp (f.mult f.l y)
  have hsub : (f.vary (f.P u)).range ≤ (f.D i).map G := by
    rintro _ ⟨z,rfl⟩
    refine ⟨c • f.mult f.l z (f.Q v), (f.D i).smul_mem _ (hm z),?_⟩
    change B d (f.mult f.l y (c • f.mult f.l z (f.Q v))) = B d (f.mult f.l z (f.P u))
    rw [he,map_add,map_smul,map_smul,map_smul,map_add,map_smul,map_smul,map_smul,hz,
      smul_zero,zero_add,f.mul_commute]
  have hb := (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  rw [f.p_range u hu,h2] at hb
  omega

theorem support_three (i : d.J) (k : d.J → K) (hk : k ∈ f.D i) (hn : k ≠ 0) :
    3 ≤ (Finset.univ.filter (fun j => k j ≠ 0)).card := by
  let S := Finset.univ.filter fun j => k j ≠ 0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change k j ≠ 0 at hj
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have hsub : S ⊆ f.g i := fun a ha => by
    by_contra he
    exact (Finset.mem_filter.mp ha).2 (hk.2 a he)
  let F (a : d.J) := k a • V a
  have hz : ∑ a ∈ S, F a = 0 := by
    have he : ∑ a ∈ S, F a = ∑ a, F a := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro a ha hn'
      have h0 : k a = 0 := by by_contra h; exact hn' (Finset.mem_filter.mpr ⟨ha,h⟩)
      simp [F,h0]
    rw [he]
    exact hk.1.1
  have hh := Finset.sum_erase_add S F hjS
  rw [hz] at hh
  by_contra! hlt
  have hcard : (S.erase j).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hjS]
    change S.card < 3 at hlt
    omega
  by_cases h0 : (S.erase j).card = 0
  · rw [Finset.card_eq_zero.mp h0,Finset.sum_empty,zero_add] at hh
    exact smul_ne_zero hj (f.nzero j) hh
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp (show (S.erase j).card = 1 by omega)
  have hlS : l ∈ S.erase j := by simp [hl]
  obtain ⟨hne,hl'⟩ := Finset.mem_erase.mp hlS
  rw [hl,Finset.sum_singleton,add_comm,← eq_neg_iff_add_eq_zero] at hh
  have he : f.a j = f.a l :=
    ((mem_stableGroup _ _ _).mp (hsub hjS)).trans ((mem_stableGroup _ _ _).mp (hsub hl')).symm
  apply f.nparallel j l (Ne.symm hne) he ((k j)⁻¹ * (-k l))
  have hu := congrArg (fun A : Mat K => (k j)⁻¹ • A) hh
  simpa only [F, inv_smul_smul₀ hj,← neg_smul, smul_smul,inv_mul_cancel₀ hj,one_smul] using hu

end R21.S2.Frame
