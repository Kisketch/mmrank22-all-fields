import Cap.W64H2ForcesPlane
import Cap.WP1A_CrossEight

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section CrossAndH2Exclusion

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Over `[Infinite K]`, any `9`-label `2`-D physical column plane `G` (`dim (supportedTests G) = 3`)
    with `h = finrank K (supportedTestImage G) = 2` is impossible. -/
theorem nine_plane_h2_excluded [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG_def : G = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hG9 : G.ncard = 9)
    (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3)
    (hH2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2) :
    False := by
  classical
  let Z0star : Submodule K (Fin 3 → K) := alg.toCoefficients.supportedTestImage G
  obtain ⟨hV_in_Z, z₁, hz₁_ne, hz₁_mem, hZ_kill_T, hV_out_Z⟩ :=
    nine_plane_h2_forces_adjacent_plane alg F hF G (fun i hi => by rw [hG_def] at hi; exact hi) hG9 hT3 hH2
  have hOF1 : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  have hOF_ne : coordinateOrthogonal F ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hOF1; omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOF_ne
  have hcross7 : {i : I | alg.W i ∈ crossSubspace x₀ z₁}.ncard ≤ 7 :=
    cross_subspace_capacity_le_seven alg hl x₀ z₁ hx₀_ne hz₁_ne
  let J : Set I := Gᶜ
  obtain ⟨G_idx, _, dirs, grp, act, hact3, hcard4, _, hspan⟩ :=
    double_plane_nine_one_sided_w64 alg hl F Z0star hF G J hG_def rfl hG9 hT3
      x₀ hx₀_ne hx₀_mem z₁ hz₁_ne hZ_kill_T hV_in_Z hV_out_Z hcross7
  -- Symmetrize to `alg.rotate.reflect` = `(Vᵀ, Uᵀ, Wᵀ)` on `Z0star`
  let algR := alg.rotate.reflect
  let G_R : Set I := {i : I | (algR.U i).transpose ∈ matricesInto (S := Fin 3) Z0star}
  have hG_sub_GR : G ⊆ G_R := fun i hi => by
    change ((alg.V i).transpose).transpose ∈ matricesInto (S := Fin 3) Z0star
    rw [Matrix.transpose_transpose]; exact hV_in_Z i hi
  have hGR_le9 : G_R.ncard ≤ 9 :=
    plane_card_le_nine_of_exterior_budget algR hl Z0star hH2 G_R (fun _ hi => hi)
  have hG_eq_GR : G = G_R := Set.eq_of_subset_of_ncard_le hG_sub_GR (by omega)
  have hGR9 : G_R.ncard = 9 := hG_eq_GR ▸ hG9
  have hT3_R : finrank K (algR.toCoefficients.supportedTests G_R) = 3 :=
    algR.nine_plane_supportedTests_dim_eq_three hl Z0star hH2 G_R (fun _ hi => hi) hGR9
  have hZ_kill_T_R : ∀ C ∈ algR.toCoefficients.supportedTests G_R, C *ᵥ x₀ = 0 := fun C hC => by
    have hCT : C.transpose ∈ alg.toCoefficients.supportedTests G := by
      rw [Coefficients.mem_supportedTests]; intro j hjG
      have hjGR : j ∉ G_R := hG_eq_GR ▸ hjG
      have htr := (Coefficients.mem_supportedTests _ _ _).mp hC j hjGR
      change trace ((alg.W j).transpose * C) = 0 at htr
      rwa [← trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, trace_mul_comm] at htr
    obtain ⟨_, hT_le_Cold⟩ := alg.seven_plane_old_output_subspace_le F x₀ hx₀_ne hx₀_mem
    have hCold : C.transpose ∈ oldOutSubspace x₀ := hT_le_Cold (hG_def ▸ hCT)
    change x₀ ᵥ* C.transpose = 0 at hCold
    ext r; simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun hCold r
  have hV_in_Z_R : ∀ i ∈ G_R, algR.V i ∈ matricesInto (S := Fin 3) F := fun i hi => by
    have hiG : i ∈ G := hG_eq_GR.symm ▸ hi
    rw [hG_def] at hiG; exact hiG
  have hV_out_Z_R : ∀ i ∈ G_R, algR.V i *ᵥ x₀ = 0 := fun i hi => by
    have hiG : i ∈ G := hG_eq_GR.symm ▸ hi
    rw [hG_def] at hiG
    have hm := (mem_matricesInto F _).mp hiG
    ext r
    have hdot : (alg.U i).transpose.vecMulLinear (Pi.single r (1 : K)) ⬝ᵥ x₀ = 0 :=
      hx₀_mem _ (hm ⟨Pi.single r 1, rfl⟩)
    simpa [algR, ExactAlgorithm.reflect, Coefficients.reflect, ExactAlgorithm.rotate,
      Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hdot
  have hcross7_R : {i : I | algR.W i ∈ crossSubspace z₁ x₀}.ncard ≤ 7 := by
    have heq : {i : I | algR.W i ∈ crossSubspace z₁ x₀} = {i : I | alg.W i ∈ crossSubspace x₀ z₁} := by
      ext i; exact mem_crossSubspace_transpose
    rw [heq]; exact hcross7
  obtain ⟨G_idx_R, _, dirs_R, grp_R, act_R, hact3_R, hcard4_R, hscale_R, _⟩ :=
    double_plane_nine_one_sided_w64 algR hl Z0star F hH2 G_R G_Rᶜ rfl rfl hGR9 hT3_R
      z₁ hz₁_ne hz₁_mem x₀ hx₀_ne hZ_kill_T_R hV_in_Z_R hV_out_Z_R hcross7_R
  -- Every `j : J` belongs to `act_R` because `3 * 4 = 12 = |J|`
  have hJ12 : Fintype.card J = 12 := by
    have hs := Set.ncard_add_ncard_compl G
    rw [Nat.card_eq_fintype_card, hl, hG9] at hs
    change 9 + J.ncard = 21 at hs; rw [Set.fintypeCard_eq_ncard]; omega
  have hJR12 : Fintype.card (G_Rᶜ : Set I) = 12 := by
    rw [Set.fintypeCard_eq_ncard, ← hG_eq_GR, ← Set.fintypeCard_eq_ncard, hJ12]
  have hgrpR_in_actR : ∀ j : (G_Rᶜ : Set I), grp_R j ∈ act_R := fun j => by
    by_contra hnot
    have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (G_Rᶜ : Set I)))
      (t := Finset.univ) (f := grp_R) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, hJR12] at hfib
    have hsplit : (∑ g : G_idx_R, (Finset.univ.filter (fun x : (G_Rᶜ : Set I) => grp_R x = g)).card) =
        (∑ g ∈ act_R, (Finset.univ.filter (fun x : (G_Rᶜ : Set I) => grp_R x = g)).card) +
        (∑ g ∈ Finset.univ.filter (fun g : G_idx_R => g ∉ act_R),
          (Finset.univ.filter (fun x : (G_Rᶜ : Set I) => grp_R x = g)).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : G_idx_R => g ∈ act_R)]
      congr 1; simp [Finset.filter_mem_eq_inter]
    have hact_sum : (∑ g ∈ act_R, (Finset.univ.filter (fun x : (G_Rᶜ : Set I) => grp_R x = g)).card) = 12 := by
      rw [Finset.sum_congr rfl fun g hg => by convert hcard4_R g hg, Finset.sum_const, hact3_R]; decide
    have hrem0 : (∑ g ∈ Finset.univ.filter (fun g : G_idx_R => g ∉ act_R),
        (Finset.univ.filter (fun x : (G_Rᶜ : Set I) => grp_R x = g)).card) = 0 := by omega
    have hcard0 := Finset.sum_eq_zero_iff.mp hrem0 (grp_R j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    have hpos : 0 < (Finset.univ.filter (fun x : (G_Rᶜ : Set I) => grp_R x = grp_R j)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
  -- Pick `g₀ ∈ act` (`|g₀| = 4`) and combine with `dirs_R` on `act_R ≃ Fin 3`
  have hact_ne : act.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g₀, hg₀⟩ := hact_ne
  let g₀_set := {j : J // grp j = g₀}
  have hcard_g₀ : Fintype.card g₀_set = 4 := by
    rw [Fintype.card_subtype]; convert hcard4 g₀ hg₀
  obtain ⟨hspan_top, k, hk_nz, hk_rel⟩ := hspan g₀ hg₀
  let eAct : act_R ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hact3_R])
  let β : Fin 3 → (Fin 3 → K) := fun c => dirs_R (eAct.symm c).1
  let jR : g₀_set → (G_Rᶜ : Set I) := fun j => ⟨j.1.1, by rw [← hG_eq_GR]; exact j.1.2⟩
  let h : g₀_set → Fin 3 := fun j => eAct ⟨grp_R (jR j), hgrpR_in_actR (jR j)⟩
  have hV_scale : ∀ j : g₀_set, ∃ c : K, c ≠ 0 ∧ alg.V j.1.1 *ᵥ z₁ = c • β (h j) := fun j => by
    obtain ⟨c, hc_nz, hc_eq⟩ := hscale_R (jR j)
    refine ⟨c, hc_nz, ?_⟩
    have hzV : z₁ ᵥ* algR.U (jR j).1 = alg.V j.1.1 *ᵥ z₁ := by
      ext r; simp [jR, algR, ExactAlgorithm.reflect, Coefficients.reflect, ExactAlgorithm.rotate,
        Matrix.transpose_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    have hdir_eq : dirs_R (grp_R (jR j)) = β (h j) := by
      dsimp [β, h]; rw [eAct.symm_apply_apply]
    rwa [hzV, hdir_eq] at hc_eq
  choose c_R hcR_nz hcR_eq using hV_scale
  have hsurj_h : Function.Surjective h := by
    by_contra hnot; simp only [Function.Surjective, not_forall] at hnot
    obtain ⟨c₀, hc₀⟩ := hnot
    let S_sub := Submodule.span K (Set.range (fun c : {c : Fin 3 // c ≠ c₀} => β c.1))
    have hle : Submodule.span K (Set.range (fun j : g₀_set => alg.V j.1.1 *ᵥ z₁)) ≤ S_sub := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only; rw [hcR_eq j]
      exact S_sub.smul_mem _ (Submodule.subset_span ⟨⟨h j, fun heq => hc₀ ⟨j, heq⟩⟩, rfl⟩)
    rw [hspan_top] at hle
    have hd := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := K) _)
    have hcard_c : Fintype.card {c : Fin 3 // c ≠ c₀} = 2 := by
      have hs := Fintype.card_subtype_compl (fun c : Fin 3 => c = c₀)
      have hu : Fintype.card {c : Fin 3 // c = c₀} = 1 := Fintype.card_unique
      rw [Fintype.card_fin, hu] at hs; exact hs
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hcard_c] at hd; omega
  have hβ_li : LinearIndependent K β := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    have htop_β : Submodule.span K (Set.range β) = ⊤ := by
      rw [eq_top_iff, ← hspan_top, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; dsimp only; rw [hcR_eq j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h j, rfl⟩)
    change Fintype.card (Fin 3) = finrank K (Submodule.span K (Set.range β))
    rw [htop_β, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrel_β : (∑ j : g₀_set, (k j * c_R j) • β (h j)) = 0 := by
    calc (∑ j : g₀_set, (k j * c_R j) • β (h j))
        = ∑ j : g₀_set, k j • (alg.V j.1.1 *ᵥ z₁) :=
          Finset.sum_congr rfl fun j _ => by rw [hcR_eq j, smul_smul]
      _ = 0 := by convert hk_rel
  exact double_plane_nine_bipartite_incompatible hcard_g₀ (fun j => k j * c_R j)
    (fun j => mul_ne_zero (hk_nz j) (hcR_nz j)) h hsurj_h β hβ_li hrel_β

end CrossAndH2Exclusion

end MMRank.ExactAlgorithm
