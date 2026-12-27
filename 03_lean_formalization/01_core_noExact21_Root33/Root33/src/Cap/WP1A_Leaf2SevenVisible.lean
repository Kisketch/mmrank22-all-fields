import Cap.WP1A_PlaneCapSevenLeaf23

set_option autoImplicit false




set_option autoImplicit false

open MMRank Matrix Module
open scoped Classical BigOperators

namespace MMRank.ExactAlgorithm

universe uK

section Leaf2SevenVisibleExterior

variable {K I : Type*} [Field K] [Fintype I]

set_option maxHeartbeats 600000 in
/-- Helper for `(n₀, n₁, m) = (2, 4, 1)` single-row defect (`x'₁ ᵥ* alg.U` vanishes on `I₀ ∪ I_shared`). -/
private theorem leaf2_single_row_241_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hz_ne : z_star ≠ 0) (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hT_span : alg.toCoefficients.supportedTests G =
      Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)))
    (I₀ I₁ I_sh : Set I) (i_star : I)
    (hG_split : G = I₀ ∪ I₁ ∪ I_sh ∪ {i_star})
    (hR_part : alg.visibleTestLabels G = I₀ ∪ I₁ ∪ I_sh)
    (hdisj01 : Disjoint I₀ I₁) (hdisj0s : Disjoint I₀ I_sh) (hdisj1s : Disjoint I₁ I_sh)
    (hi_star_not_vis : i_star ∉ alg.visibleTestLabels G)
    (hI₀_card : I₀.ncard = 2) (hI₁_card : I₁.ncard = 4) (hIsh_card : I_sh.ncard = 1)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hI₁_zero : ∀ i ∈ I₁, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0)
    (hIsh_pure : ∀ i ∈ I_sh, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_u0 : ∃ u₀ : Fin 3 → K, ∀ i ∈ I₁, x'₀ ᵥ* alg.U i ∈ Submodule.span K {u₀})
    (hV_vis_kill : ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) :
    False := by
  classical
  haveI : UpstreamW64Capacities K I :=
    { cross_le_seven := fun alg' hl' x₀ z₁ hx₀ hz₁ =>
        (Set.ncard_le_ncard (s := {i : I | alg'.W i ∈ crossSubspaceEp x₀ z₁})
          (t := {i : I | alg'.W i ∈ crossSubspace x₀ z₁})
          (fun _ ⟨f, g, hfg⟩ => ⟨f, g, hfg⟩) (Set.toFinite _)).trans
          (alg'.cross_subspace_capacity_le_seven hl' x₀ z₁ hx₀ hz₁)
      plane_le_eight := fun alg' hl' F' hF' =>
        plane_card_le_eight_unconditional alg' hl' F' hF'
      sub_one_length_ge_twenty_one := fun _ _ alg' =>
        alg'.length_bound_twenty_one rfl rfl rfl }
  have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h00; exact one_ne_zero h00.symm
  have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h11; exact one_ne_zero h11.symm
  have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf00; exact one_ne_zero hf00.symm
  have hz₁_ne : z₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf11; exact one_ne_zero hf11.symm
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm
  have hi_star_G : i_star ∈ G := by rw [hG_split]; simp
  have hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G := hT_span.ge
  let d := buildEightPlaneRegularExtData alg hl F hF G hG8 hGF
  let Cnorm := extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub
  have hprops := extNormMatrix_props d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let ePair := extNormPairEquiv d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hz₀_ne hz₁_ne
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let row0 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₀ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  let row1 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₁ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  have hli_x : LinearIndependent K ![x₀, x₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 = 0 := by
      have hd := congrArg (fun v => x'₀ ⬝ᵥ v) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_add, dotProduct_smul,
        smul_eq_mul, h00, h01, mul_one, mul_zero, add_zero, dotProduct_zero] at hd; exact hd
    have h1 : c 1 = 0 := by
      have hd := congrArg (fun v => x'₁ ⬝ᵥ v) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_add, dotProduct_smul,
        smul_eq_mul, h10, h11, mul_one, mul_zero, zero_add, dotProduct_zero] at hd; exact hd
    intro i; fin_cases i <;> [exact h0; exact h1]
  have hli_f : LinearIndependent K ![f₀, f₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 = 0 := by
      have hd := congrArg (fun v => v ⬝ᵥ z₀) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_dotProduct, smul_dotProduct,
        smul_eq_mul, hf00, hf10, mul_one, mul_zero, add_zero, zero_dotProduct] at hd; exact hd
    have h1 : c 1 = 0 := by
      have hd := congrArg (fun v => v ⬝ᵥ z₁) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_dotProduct, smul_dotProduct,
        smul_eq_mul, hf01, hf11, mul_one, mul_zero, zero_add, zero_dotProduct] at hd; exact hd
    intro i; fin_cases i <;> [exact h0; exact h1]
  obtain ⟨f_star, hfs0, hfs1, hfsz⟩ := exists_dual_third_of_axis f₀ f₁ z₀ z₁ z_star hz_ne hf00 hf01 hf10 hf11 hf0z hf1z
  let D0_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
  let D1_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₁})
  let D₀M : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg.V '' (I₀ ∪ I_sh))
  let D₁_sub : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K (alg.V '' I₁)
  let B01 : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀, f₁})
  have hD0_base_le : D0_base ≤ D₀M := by
    intro B hB
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₀_ne
    have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v f₀ := by
      refine ⟨fun r => B r c₀ * (f₀ c₀)⁻¹, ?_⟩
      ext r c
      have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({f₀} : Set (Fin 3 → K)) :=
        (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
      have hrc : ∀ j, B r j = k * f₀ j := fun j => by
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using (congrFun hk j).symm
      calc B r c = k * f₀ c := hrc c
        _ = (B r c₀ * (f₀ c₀)⁻¹) * f₀ c := by rw [hrc c₀, mul_assoc k, mul_inv_cancel₀ hc₀, mul_one]
    obtain ⟨v, rfl⟩ := hM_eq
    have hex := alg.rotate.rotate.exact_formula (vecMulVec x₀ f₀) (vecMulVec v x'₀)
    have hlhs : vecMulVec v x'₀ * vecMulVec x₀ f₀ = vecMulVec v f₀ := by
      rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, h00, one_smul]
    rw [hlhs] at hex
    change vecMulVec v f₀ = ∑ i : I, (trace (alg.W i * vecMulVec x₀ f₀) * trace (alg.U i * vecMulVec v x'₀)) • alg.V i at hex
    rw [hex]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hiG : i ∈ G
    · rw [hG_split] at hiG
      rcases hiG with ((hi0 | hi1) | hish) | his
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Or.inl hi0, rfl⟩)
      · rw [show trace (alg.W i * vecMulVec x₀ f₀) = 0 from hI₁_zero i hi1, zero_mul, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Or.inr hish, rfl⟩)
      · have hnot : i ∉ alg.visibleTestLabels G := (Set.mem_singleton_iff.mp his) ▸ hi_star_not_vis
        have h0 : alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 :=
          Classical.not_not.mp fun hnz => hnot ⟨_, hξ₀, hnz⟩
        rw [show trace (alg.W i * vecMulVec x₀ f₀) = 0 from h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
    · have h0 : trace (alg.W i * vecMulVec x₀ f₀) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hξ₀ i hiG
      rw [h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
  have hD1_base_le : D1_base ≤ D₁_sub := by
    intro B hB
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₁_ne
    have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v f₁ := by
      refine ⟨fun r => B r c₀ * (f₁ c₀)⁻¹, ?_⟩
      ext r c
      have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({f₁} : Set (Fin 3 → K)) :=
        (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
      have hrc : ∀ j, B r j = k * f₁ j := fun j => by
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using (congrFun hk j).symm
      calc B r c = k * f₁ c := hrc c
        _ = (B r c₀ * (f₁ c₀)⁻¹) * f₁ c := by rw [hrc c₀, mul_assoc k, mul_inv_cancel₀ hc₀, mul_one]
    obtain ⟨v, rfl⟩ := hM_eq
    have hex := alg.rotate.rotate.exact_formula (vecMulVec x₁ f₁) (vecMulVec v x'₁)
    have hlhs : vecMulVec v x'₁ * vecMulVec x₁ f₁ = vecMulVec v f₁ := by
      rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, h11, one_smul]
    rw [hlhs] at hex
    change vecMulVec v f₁ = ∑ i : I, (trace (alg.W i * vecMulVec x₁ f₁) * trace (alg.U i * vecMulVec v x'₁)) • alg.V i at hex
    rw [hex]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hiG : i ∈ G
    · rw [hG_split] at hiG
      rcases hiG with ((hi0 | hi1) | hish) | his
      · rw [show trace (alg.W i * vecMulVec x₁ f₁) = 0 from (hI₀_pure i hi0).2, zero_mul, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
      · obtain ⟨u, hu⟩ := hIsh_pure i hish
        have h0 : trace (alg.U i * vecMulVec v x'₁) = 0 := by
          change vecMulVec x₀ u = alg.U i at hu
          rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct]
        rw [h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · have hnot : i ∉ alg.visibleTestLabels G := (Set.mem_singleton_iff.mp his) ▸ hi_star_not_vis
        have h0 : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 :=
          Classical.not_not.mp fun hnz => hnot ⟨_, hξ₁, hnz⟩
        rw [show trace (alg.W i * vecMulVec x₁ f₁) = 0 from h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
    · have h0 : trace (alg.W i * vecMulVec x₁ f₁) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hξ₁ i hiG
      rw [h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
  have hD0M_le3 : finrank K D₀M ≤ 3 := by
    have hu := Set.ncard_union_le I₀ I_sh
    exact (finrank_span_le_card (R := K) _).trans (by
      rw [← Set.ncard_eq_toFinset_card']; exact (Set.ncard_image_le (Set.toFinite _)).trans (by omega))
  have hD1_le4 : finrank K D₁_sub ≤ 4 :=
    (finrank_span_le_card (R := K) _).trans (by
      rw [← Set.ncard_eq_toFinset_card']; exact (Set.ncard_image_le (Set.toFinite _)).trans (by omega))
  have hD1_sub_B01 : D₁_sub ≤ B01 := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi1, rfl⟩
    have hi_vis : i ∈ alg.visibleTestLabels G := by rw [hR_part]; exact Or.inl (Or.inr hi1)
    have hvz : alg.V i *ᵥ z_star = 0 := hV_vis_kill i hi_vis
    have htop_z : Submodule.span K (Set.range ![z₀, z₁, z_star]) = ⊤ := by
      have hli_z : LinearIndependent K ![z₀, z₁, z_star] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have c0 : c 0 = 0 := by
          have hd := congrArg (fun u => f₀ ⬝ᵥ u) hc
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
            dotProduct_add, dotProduct_smul, smul_eq_mul, hf00, hf01, hf0z, mul_one, mul_zero, add_zero, zero_add, dotProduct_zero] at hd
          rw [show ![z₁, z_star] (Fin.succ 0) = z_star from rfl, hf0z, mul_zero, add_zero] at hd; exact hd
        have c1 : c 1 = 0 := by
          have hd := congrArg (fun u => f₁ ⬝ᵥ u) hc
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
            dotProduct_add, dotProduct_smul, smul_eq_mul, hf10, hf11, hf1z, mul_one, mul_zero, add_zero, zero_add, dotProduct_zero] at hd
          rw [show ![z₁, z_star] (Fin.succ 0) = z_star from rfl, hf1z, mul_zero, add_zero] at hd; exact hd
        have c2 : c 2 = 0 := by
          have hc' : c 2 • z_star = 0 := by simpa [Fin.sum_univ_three, c0, c1] using hc
          exact (smul_eq_zero.mp hc').resolve_right hz_ne
        intro k; fin_cases k <;> [exact c0; exact c1; exact c2]
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_z, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    change alg.V i ∈ matricesInto (S := Fin 3) (Submodule.span K {f₀, f₁})
    rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
    let v := (alg.V i).vecMulLinear r
    have hv_z : v ⬝ᵥ z_star = 0 := by
      change (r ᵥ* alg.V i) ⬝ᵥ z_star = 0
      rw [← dotProduct_mulVec_eq_vecMul_w7, hvz, dotProduct_zero]
    let w : Fin 3 → K := (v ⬝ᵥ z₀) • f₀ + (v ⬝ᵥ z₁) • f₁
    have hv_eq : v = w := by
      have heq_z : ∀ z ∈ Submodule.span K (Set.range ![z₀, z₁, z_star]), v ⬝ᵥ z = w ⬝ᵥ z := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨k, rfl⟩ := h; fin_cases k
          · dsimp [w]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf00, hf10, mul_one, mul_zero, add_zero]
          · dsimp [w]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf01, hf11, mul_one, mul_zero, zero_add]
          · dsimp [w]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hf0z, hf1z, mul_zero, add_zero, hv_z]
        | zero => simp
        | add _ _ _ _ ih1 ih2 => simp only [dotProduct_add, ih1, ih2]
        | smul k _ _ ih => simp only [dotProduct_smul, smul_eq_mul, ih]
      ext j
      have h1 := heq_z (Pi.single j 1) (htop_z ▸ Submodule.mem_top)
      simpa [dotProduct, Pi.single_apply] using h1
    change v ∈ Submodule.span K {f₀, f₁}
    rw [hv_eq]; exact (Submodule.span K {f₀, f₁}).add_mem
      ((Submodule.span K {f₀, f₁}).smul_mem _ (Submodule.subset_span (by simp)))
      ((Submodule.span K {f₀, f₁}).smul_mem _ (Submodule.subset_span (by simp)))
  -- Prove `alg.V i_star *ᵥ z_star ≠ 0`:
  have hβstar_ne : alg.V i_star *ᵥ z_star ≠ 0 := fun h0 => by
    refine alg.eight_plane_p8_delta_zero_excluded hl F hF G hG8 hGF z_star hz_ne fun i hiG => ?_
    by_cases hiV : i ∈ alg.visibleTestLabels G
    · exact hV_vis_kill i hiV
    · have him : i = i_star := by
        rw [hG_split, ← hR_part] at hiG
        rcases hiG with hi | his
        · exact False.elim (hiV hi)
        · exact Set.mem_singleton_iff.mp his
      rw [him]; exact h0
  -- Find `G_full : d.G_idx` with `finrank K ((d.B_g G_full).map eZ) = 3`:
  let eZ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
    { toFun := fun M => M *ᵥ z_star
      map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ z_star
      map_smul' := fun c M => Matrix.smul_mulVec c M z_star }
  have hCnorm_eq : ∀ s : d.S, (Cnorm s).1 = vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s) := fun s => by
    have hli3 : LinearIndependent K ![x'₀, x'₁, d.x₀_orth] := by
      have horth_x0 : d.x₀_orth ⬝ᵥ x₀ = 0 := by rw [dotProduct_comm]; exact d.hx₀_orth_mem x₀ hx₀F
      have horth_x1 : d.x₀_orth ⬝ᵥ x₁ = 0 := by rw [dotProduct_comm]; exact d.hx₀_orth_mem x₁ hx₁F
      rw [Fintype.linearIndependent_iff]; intro c hc
      have c0 : c 0 = 0 := by
        have hd := congrArg (fun v : Fin 3 → K => v ⬝ᵥ x₀) hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          add_dotProduct, smul_dotProduct, smul_eq_mul, h00, h10, horth_x0, mul_one, mul_zero, add_zero, zero_add, zero_dotProduct] at hd
        rw [show ![x'₁, d.x₀_orth] (Fin.succ 0) = d.x₀_orth from rfl, horth_x0, mul_zero, add_zero] at hd; exact hd
      have c1 : c 1 = 0 := by
        have hd := congrArg (fun v : Fin 3 → K => v ⬝ᵥ x₁) hc
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          add_dotProduct, smul_dotProduct, smul_eq_mul, h01, h11, horth_x1, mul_one, mul_zero, add_zero, zero_add, zero_dotProduct] at hd
        rw [show ![x'₁, d.x₀_orth] (Fin.succ 0) = d.x₀_orth from rfl, horth_x1, mul_zero, add_zero] at hd; exact hd
      have c2 : c 2 = 0 := by
        have hc' : c 2 • d.x₀_orth = 0 := by simpa [Fin.sum_univ_three, c0, c1] using hc
        exact (smul_eq_zero.mp hc').resolve_right d.hx₀_orth_ne
      intro i; fin_cases i <;> [exact c0; exact c1; exact c2]
    have htop3 : Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    ext r c
    have h0_eq : x'₀ ᵥ* (Cnorm s).1 = x'₀ ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      rw [Matrix.vecMul_add, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h00, h01, one_smul, zero_smul, add_zero]; rfl
    have h1_eq : x'₁ ᵥ* (Cnorm s).1 = x'₁ ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      rw [Matrix.vecMul_add, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7, h10, h11, zero_smul, one_smul, zero_add]; rfl
    have horth_eq : d.x₀_orth ᵥ* (Cnorm s).1 = d.x₀_orth ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := by
      have hx00 : d.x₀_orth ⬝ᵥ x₀ = 0 := by rw [dotProduct_comm]; exact d.hx₀_orth_mem x₀ hx₀F
      have hx01 : d.x₀_orth ⬝ᵥ x₁ = 0 := by rw [dotProduct_comm]; exact d.hx₀_orth_mem x₁ hx₁F
      rw [(Cnorm s).2, Matrix.vecMul_add, vecMul_vecMulVec_w7, vecMul_vecMulVec_w7,
        hx00, hx01, zero_smul, zero_smul, add_zero]
    have hall : ∀ v ∈ Submodule.span K (Set.range ![x'₀, x'₁, d.x₀_orth]),
        v ᵥ* (Cnorm s).1 = v ᵥ* (vecMulVec x₀ (row0 s) + vecMulVec x₁ (row1 s)) := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; fin_cases k <;> [exact h0_eq; exact h1_eq; exact horth_eq]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [Matrix.add_vecMul, Matrix.add_vecMul, ih1, ih2]
      | smul k _ _ ih => rw [Matrix.smul_vecMul, Matrix.smul_vecMul, ih]
    have hv := congrFun (hall (Pi.single r 1) (htop3 ▸ Submodule.mem_top)) c
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hv
  let η : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => (row0 s ⬝ᵥ z_star) • x₀ + (row1 s ⬝ᵥ z_star) • x₁
      map_add' := fun _ _ => by simp only [map_add, add_dotProduct, add_smul]; abel
      map_smul' := fun _ _ => by simp only [map_smul, smul_dotProduct, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hCnorm_z : ∀ s : d.S, (Cnorm s).1 *ᵥ z_star = η s := fun s => by
    rw [hCnorm_eq s, Matrix.add_mulVec, mulVec_vecMulVec_w7, mulVec_vecMulVec_w7]
    rfl
  have hη_surj : ∀ x ∈ F, ∃ s : d.S, η s = x := fun x hx => by
    rw [hF_span] at hx; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨s, hs⟩ := ePair.surjective
      (⟨a • f_star, by change z₀ ⬝ᵥ (a • f_star) = 0; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hfs0, mul_zero]⟩,
       ⟨b • f_star, by change z₁ ⬝ᵥ (b • f_star) = 0; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hfs1, mul_zero]⟩)
    have h0 : row0 s = a • f_star := congrArg Subtype.val (congrArg Prod.fst hs)
    have h1 : row1 s = b • f_star := congrArg Subtype.val (congrArg Prod.snd hs)
    refine ⟨s, ?_⟩
    change (row0 s ⬝ᵥ z_star) • x₀ + (row1 s ⬝ᵥ z_star) • x₁ = a • x₀ + b • x₁
    rw [h0, h1, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hfsz, mul_one, mul_one]
  have haxis_one : ∀ (g : d.G_idx) (τ : d.K_g g) (ρ : Fin 3 → K),
      (∀ b ∈ d.B_g g, (b *ᵥ z_star) ⬝ᵥ ρ = 0) →
      vecMulVec (η τ.1) ρ = (((alg.V i_star *ᵥ z_star) ⬝ᵥ ρ) * trace (alg.W i_star * (Cnorm τ.1).1)) • alg.U i_star := by
    intro g τ ρ hBρ
    have hex := alg.rotate.exact_formula (vecMulVec z_star ρ) (Cnorm τ.1).1
    have hlhs : (Cnorm τ.1).1 * vecMulVec z_star ρ = vecMulVec (η τ.1) ρ := by rw [matrix_mul_vecMulVec_w7, hCnorm_z]
    rw [hlhs] at hex
    have hsum_single : (∑ i : I, (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ.1).1)) • alg.U i) =
        (trace (alg.V i_star * vecMulVec z_star ρ) * trace (alg.W i_star * (Cnorm τ.1).1)) • alg.U i_star := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_star)]
      have hrest0 : ∑ i ∈ Finset.univ.erase i_star,
          (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ.1).1)) • alg.U i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : i ≠ i_star := (Finset.mem_erase.mp hi).1
        by_cases hiG : i ∈ G
        · have hiV : i ∈ alg.visibleTestLabels G := by
            rw [hG_split, ← hR_part] at hiG
            rcases hiG with hi_vis | his
            · exact hi_vis
            · exact False.elim (hne (Set.mem_singleton_iff.mp his))
          rw [trace_mul_vecMulVec_w7, hV_vis_kill i hiV, dotProduct_zero, zero_mul, zero_smul]
        · by_cases hα : d.α i = d.dirs g
          · have hBi : alg.V i ∈ d.B_g g := by
              rw [d.hBg_def g]; exact Submodule.subset_span ⟨⟨⟨i, hiG⟩, hα⟩, rfl⟩
            rw [trace_mul_vecMulVec_w7, dotProduct_comm, hBρ _ hBi, zero_mul, zero_smul]
          · have hsupp := d.hsupp g τ ⟨i, hiG⟩ hα
            have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ.1)) ⟨i, hiG⟩
            rw [d.hq_eval (Cnorm τ.1) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
            obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
            have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
            rw [hdot1] at hsupp
            rw [(mul_eq_zero.mp hsupp).resolve_left hc_nz, mul_zero, zero_smul]
      rw [hrest0, add_zero]
    change vecMulVec (η τ.1) ρ = ∑ i : I, (trace (alg.V i * vecMulVec z_star ρ) * trace (alg.W i * (Cnorm τ.1).1)) • alg.U i at hex
    rw [hex, hsum_single, trace_mul_vecMulVec_w7, dotProduct_comm ρ]
  have hex_full : ∃ G_full : d.G_idx, finrank K ((d.B_g G_full).map eZ) = 3 := by
    by_contra! hall_lt3
    have hall_le2 : ∀ g : d.G_idx, finrank K ((d.B_g g).map eZ) ≤ 2 := fun g => by
      have hm := Submodule.finrank_le ((d.B_g g).map eZ)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
      have := hall_lt3 g; omega
    have hη_col_line : ∀ (g : d.G_idx) (τ : d.K_g g), η τ.1 ≠ 0 →
        ∃ (c : K), c ≠ 0 ∧ (alg.U i_star).transpose ∈ matricesInto (S := Fin 3) (Submodule.span K {η τ.1}) ∧
          True := fun g τ hη_ne => by
      have hdim_eq2 : finrank K ((d.B_g g).map eZ) = 2 := by
        by_contra hne2
        have hle1 : finrank K ((d.B_g g).map eZ) ≤ 1 := by have := hall_le2 g; omega
        have horth2 : 2 ≤ finrank K (coordinateOrthogonal ((d.B_g g).map eZ)) := by
          rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
        have hinter : coordinateOrthogonal ((d.B_g g).map eZ) ⊓ coordinateOrthogonal (Submodule.span K {alg.V i_star *ᵥ z_star}) ≠ ⊥ := by
          by_contra hbot
          have hs := Submodule.finrank_sup_add_finrank_inf_eq (coordinateOrthogonal ((d.B_g g).map eZ))
            (coordinateOrthogonal (Submodule.span K {alg.V i_star *ᵥ z_star}))
          have hdim_s : finrank K (coordinateOrthogonal (Submodule.span K {alg.V i_star *ᵥ z_star})) = 2 := by
            rw [finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton hβstar_ne]
          have hsup3 := Submodule.finrank_le (coordinateOrthogonal ((d.B_g g).map eZ) ⊔
            coordinateOrthogonal (Submodule.span K {alg.V i_star *ᵥ z_star}))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsup3
          rw [hbot, finrank_bot, add_zero] at hs; omega
        obtain ⟨ρ, ⟨hρB, hρβ⟩, hρ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
        have hdotβ : (alg.V i_star *ᵥ z_star) ⬝ᵥ ρ = 0 := hρβ _ (Submodule.subset_span rfl)
        have hsl := haxis_one g τ ρ (fun b hb => hρB _ ⟨b, hb, rfl⟩)
        rw [hdotβ, zero_mul, zero_smul] at hsl
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη_ne; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hρ_ne
        exact mul_ne_zero hi₀ hj₀ (congrFun (congrFun hsl i₀) j₀)
      have horth1 : finrank K (coordinateOrthogonal ((d.B_g g).map eZ)) = 1 := by
        rw [finrank_coordinateOrthogonal, Fintype.card_fin, hdim_eq2]
      have horth_ne : coordinateOrthogonal ((d.B_g g).map eZ) ≠ ⊥ := fun hb => by
        rw [hb, finrank_bot] at horth1; omega
      obtain ⟨ω, hω_mem, hω_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      have hωβ : (alg.V i_star *ᵥ z_star) ⬝ᵥ ω ≠ 0 := fun h0 => by
        have hsl := haxis_one g τ ω (fun b hb => hω_mem _ ⟨b, hb, rfl⟩)
        rw [h0, zero_mul, zero_smul] at hsl
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη_ne; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hω_ne
        exact mul_ne_zero hi₀ hj₀ (congrFun (congrFun hsl i₀) j₀)
      have hsl := haxis_one g τ ω (fun b hb => hω_mem _ ⟨b, hb, rfl⟩)
      have hW_ne : trace (alg.W i_star * (Cnorm τ.1).1) ≠ 0 := fun h0 => by
        rw [h0, mul_zero, zero_smul] at hsl
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hη_ne; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hω_ne
        exact mul_ne_zero hi₀ hj₀ (congrFun (congrFun hsl i₀) j₀)
      let c := ((alg.V i_star *ᵥ z_star) ⬝ᵥ ω) * trace (alg.W i_star * (Cnorm τ.1).1)
      refine ⟨c, mul_ne_zero hωβ hW_ne, ?_, trivial⟩
      rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
      have hU_eq : alg.U i_star = c⁻¹ • vecMulVec (η τ.1) ω := by
        change c⁻¹ • vecMulVec (η τ.1) ω = alg.U i_star |> fun _ => _
        rw [hsl]; ext a b; simp [c, smul_eq_mul]; field_simp [mul_ne_zero hωβ hW_ne]
      have heq : (alg.U i_star).transpose.vecMulLinear q = (c⁻¹ * (q ⬝ᵥ ω)) • η τ.1 := by
        rw [hU_eq]; ext r
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.transpose_apply, vecMulVec, dotProduct,
          Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    -- Two `η τ₁, η τ₂` independent in `F` give contradiction since `(alg.U i_star).transpose` is nonzero in `matricesInto` of both!
    obtain ⟨g₁, τ₁, hη1⟩ : ∃ (g₁ : d.G_idx) (τ₁ : d.K_g g₁), η τ₁.1 ≠ 0 := by
      obtain ⟨s₀, hs₀⟩ := hη_surj x₀ hx₀F; by_contra! hall0
      apply hx₀_ne; rw [← hs₀, ← d.hproj_sum s₀, map_sum]; exact Finset.sum_eq_zero fun g _ => hall0 g (d.proj g s₀)
    obtain ⟨g₂, τ₂, hη2_not⟩ : ∃ (g₂ : d.G_idx) (τ₂ : d.K_g g₂), η τ₂.1 ∉ Submodule.span K {η τ₁.1} := by
      by_contra! hall
      have hFle1 : finrank K F ≤ 1 := (Submodule.finrank_mono fun x hx => by
        obtain ⟨s, hs⟩ := hη_surj x hx; rw [← hs, ← d.hproj_sum s, map_sum]
        exact Submodule.sum_mem _ fun g _ => hall g (d.proj g s)).trans ((finrank_span_le_card (R := K) _).trans (by simp))
      omega
    have hη2 : η τ₂.1 ≠ 0 := fun hz => hη2_not (hz ▸ Submodule.zero_mem _)
    obtain ⟨_, _, hM1, _⟩ := hη_col_line g₁ τ₁ hη1
    obtain ⟨_, _, hM2, _⟩ := hη_col_line g₂ τ₂ hη2
    have hU0 : alg.U i_star = 0 := by
      ext a b
      have h1 := (mem_matricesInto _ (alg.U i_star).transpose).mp hM1 ⟨Pi.single b 1, rfl⟩
      have h2 := (mem_matricesInto _ (alg.U i_star).transpose).mp hM2 ⟨Pi.single b 1, rfl⟩
      obtain ⟨k1, hk1⟩ := Submodule.mem_span_singleton.mp h1
      obtain ⟨k2, hk2⟩ := Submodule.mem_span_singleton.mp h2
      have hk10 : k1 = 0 := by
        by_contra hkn0; apply hη2_not
        have hcol : k1 • η τ₁.1 = k2 • η τ₂.1 := hk1.trans hk2.symm
        by_cases hk20 : k2 = 0
        · rw [hk20, zero_smul] at hcol; exact False.elim (hη1 ((smul_eq_zero.mp hcol).resolve_left hkn0))
        · rw [show η τ₂.1 = (k2⁻¹ * k1) • η τ₁.1 from by
            rw [← smul_smul, hcol, smul_smul, inv_mul_cancel₀ hk20, one_smul]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have h0col : (alg.U i_star).transpose.vecMulLinear (Pi.single b 1) = 0 := by rw [← hk1, hk10, zero_smul]
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.transpose_apply, dotProduct, Pi.single_apply] using congrFun h0col a
    exact U_ne_zero_at_twenty_one alg hl i_star hU0
  obtain ⟨G_full, hGf_dim3⟩ := hex_full
  have hGf_r3 : d.r G_full = 3 := by
    have h3le := (hGf_dim3 ▸ Submodule.finrank_map_le eZ (d.B_g G_full))
    have := d.hr_le3 G_full; rw [← d.hr_def G_full] at h3le; omega
  have hGf_disj_B01 : d.B_g G_full ⊓ B01 = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨hMB, hM01⟩
    have hMz : M *ᵥ z_star = 0 := by
      ext r
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp ((mem_matricesInto _ M).mp hM01 ⟨Pi.single r 1, rfl⟩)
      have hrow : M r = a • f₀ + b • f₁ := by
        ext j; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using (congrFun hab j).symm
      change M r ⬝ᵥ z_star = 0; rw [hrow, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf0z, hf1z, mul_zero, mul_zero, add_zero]
    let fZ := eZ.domRestrict (d.B_g G_full)
    have hd := fZ.finrank_range_add_finrank_ker
    have hrng : fZ.range = (d.B_g G_full).map eZ := by ext x; simp [fZ, LinearMap.domRestrict]
    rw [hrng, hGf_dim3, ← d.hr_def G_full, hGf_r3] at hd
    have hker0 : fZ.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hm : (⟨M, hMB⟩ : d.B_g G_full) ∈ fZ.ker := hMz
    rw [hker0, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm
  -- Row 0 bound `finrank ((d.K_g G_full).map row0) ≤ 1` (`f₁ ∉ (d.K_g G_full).map row0` via `hI₁_u0` + `hGf_disj_B01`!):
  have hD0M_eq : D₀M = D0_base := by
    have hD0_dim3 : finrank K D0_base = 3 := by
      rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₀_ne]
    have hle := Submodule.finrank_mono hD0_base_le
    exact (Submodule.eq_of_le_of_finrank_eq hD0_base_le (by omega)).symm
  have hrow0_le1 : finrank K ((d.K_g G_full).map row0) ≤ 1 := by
    by_contra! hgt1
    have hmap_top : (d.K_g G_full).map row0 = coordinateHyperplane z₀ := Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨τ, _, rfl⟩; exact hprops.2.1 τ) (by
        have hh := finrank_coordinateHyperplane_add_one z₀ hz₀_ne; rw [Fintype.card_fin] at hh
        have hle2 : finrank K ((d.K_g G_full).map row0) ≤ finrank K (coordinateHyperplane z₀) :=
          Submodule.finrank_mono (by rintro _ ⟨τ, _, rfl⟩; exact hprops.2.1 τ)
        omega)
    have hf1_in_z0 : f₁ ∈ coordinateHyperplane z₀ := by change z₀ ⬝ᵥ f₁ = 0; rw [dotProduct_comm, hf10]
    have hm : f₁ ∈ (d.K_g G_full).map row0 := hmap_top ▸ hf1_in_z0
    obtain ⟨τ, hτ_mem, hτ_f1⟩ := hm
    obtain ⟨u₀_i1, hu₀_i1⟩ := hI₁_u0
    have hdim_ge2 : ∀ v : Fin 3 → K, 2 ≤ finrank K (coordinateHyperplane v) := fun v => by
      by_cases hv : v = 0
      · have htop : coordinateHyperplane v = ⊤ := by
          rw [eq_top_iff]; intro x _; change v ⬝ᵥ x = 0; rw [hv, zero_dotProduct]
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
      · have hh := finrank_coordinateHyperplane_add_one v hv; rw [Fintype.card_fin] at hh; omega
    have hinter_ne : coordinateHyperplane u₀_i1 ⊓ coordinateHyperplane (x'₀ ᵥ* alg.U i_star) ≠ ⊥ := by
      intro hbot
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (coordinateHyperplane u₀_i1)
        (coordinateHyperplane (x'₀ ᵥ* alg.U i_star))
      have hsup3 := Submodule.finrank_le (coordinateHyperplane u₀_i1 ⊔ coordinateHyperplane (x'₀ ᵥ* alg.U i_star))
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsup3
      rw [hbot, finrank_bot, add_zero] at hs
      have := hdim_ge2 u₀_i1; have := hdim_ge2 (x'₀ ᵥ* alg.U i_star); omega
    obtain ⟨y₀, ⟨hy₀_u0, hy₀_star⟩, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter_ne
    have hmem_sup : vecMulVec y₀ f₁ ∈ d.B_g G_full ⊔ D0_base := by
      rw [← hτ_f1]
      refine ext_row_slice_inclusion_w7 d G_full ⟨τ, hτ_mem⟩ (Cnorm τ) (hprops.1 τ) x'₀
        (coordinateHyperplane u₀_i1 ⊓ coordinateHyperplane (x'₀ ᵥ* alg.U i_star)) D0_base ?_ y₀ ⟨hy₀_u0, hy₀_star⟩
      intro i hiG w ⟨hw_u0, hw_star⟩
      rw [hG_split] at hiG
      rcases hiG with ((hi0 | hi1) | hish) | his
      · exact Or.inr (hD0M_eq ▸ Submodule.subset_span ⟨i, Or.inl hi0, rfl⟩)
      · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hu₀_i1 i hi1)
        exact Or.inl (by rw [← hk, smul_dotProduct, smul_eq_mul, show u₀_i1 ⬝ᵥ w = 0 from hw_u0, mul_zero])
      · exact Or.inr (hD0M_eq ▸ Submodule.subset_span ⟨i, Or.inr hish, rfl⟩)
      · rw [Set.mem_singleton_iff.mp his]; exact Or.inl hw_star
    obtain ⟨b, hb, M₀, hM₀, hbm⟩ := Submodule.mem_sup.mp hmem_sup
    have hM₀_B01 : M₀ ∈ B01 := by
      change M₀ ∈ matricesInto (S := Fin 3) (Submodule.span K {f₀, f₁})
      rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
      exact Submodule.span_mono (by intro x hx; exact Or.inl hx) ((mem_matricesInto _ M₀).mp hM₀ ⟨r, rfl⟩)
    have hvf1_B01 : vecMulVec y₀ f₁ ∈ B01 := by
      change vecMulVec y₀ f₁ ∈ matricesInto (S := Fin 3) (Submodule.span K {f₀, f₁})
      rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
      have heq : (vecMulVec y₀ f₁).vecMulLinear r = (r ⬝ᵥ y₀) • f₁ := by
        ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Finset.sum_mul, mul_assoc]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hb0 : b = 0 := by
      have hb_in : b ∈ d.B_g G_full ⊓ B01 := ⟨hb, by
        have : b = vecMulVec y₀ f₁ - M₀ := eq_sub_of_add_eq hbm
        rw [this]; exact B01.sub_mem hvf1_B01 hM₀_B01⟩
      exact (Submodule.mem_bot K).mp (hGf_disj_B01 ▸ hb_in)
    rw [hb0, zero_add] at hbm
    have hvf1_D0 : vecMulVec y₀ f₁ ∈ D0_base := hbm ▸ hM₀
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hy₀_ne
    have hrow_in := (mem_matricesInto _ (vecMulVec y₀ f₁)).mp hvf1_D0 ⟨Pi.single r₀ 1, rfl⟩
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hrow_in
    have hdot := congrArg (fun v => v ⬝ᵥ z₁) hk
    have hrhs : ((vecMulVec y₀ f₁).vecMulLinear (Pi.single r₀ 1)) ⬝ᵥ z₁ = y₀ r₀ := by
      have heq : (vecMulVec y₀ f₁).vecMulLinear (Pi.single r₀ 1) = y₀ r₀ • f₁ := by
        ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
      rw [heq, smul_dotProduct, smul_eq_mul, hf11, mul_one]
    rw [hrhs, smul_dotProduct, smul_eq_mul, hf01, mul_zero] at hdot
    exact hr₀ hdot.symm
  -- Row 1 bound `finrank ((d.K_g G_full).map row1) ≤ 1` (`f₀ ∉ (d.K_g G_full).map row1`):
  have hrow1_le1 : finrank K ((d.K_g G_full).map row1) ≤ 1 := by
    by_contra! hgt1
    have hf0_in_z1 : f₀ ∈ coordinateHyperplane z₁ := by change z₁ ⬝ᵥ f₀ = 0; rw [dotProduct_comm, hf01]
    have hmap_top : (d.K_g G_full).map row1 = coordinateHyperplane z₁ := Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨τ, _, rfl⟩; exact hprops.2.2.1 τ) (by
        have hh := finrank_coordinateHyperplane_add_one z₁ hz₁_ne; rw [Fintype.card_fin] at hh
        have hle2 := Submodule.finrank_mono (show (d.K_g G_full).map row1 ≤ coordinateHyperplane z₁ by
          rintro _ ⟨τ, _, rfl⟩; exact hprops.2.2.1 τ)
        omega)
    obtain ⟨τ, hτ_mem, hτ_f0⟩ : ∃ τ ∈ d.K_g G_full, row1 τ = f₀ := by
      have hm : f₀ ∈ (d.K_g G_full).map row1 := hmap_top ▸ hf0_in_z1; exact hm
    let ψ_0 : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun y => vecMulVec y f₀
        map_add' := fun a b => by ext r c; simp [vecMulVec, add_mul]
        map_smul' := fun k a => by ext r c; simp [vecMulVec]; ring }
    have hψ_inj : Function.Injective ψ_0 := fun a b heq => by
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hf₀_ne
      ext r; have h1 := congrFun (congrFun heq r) c₀
      simp only [ψ_0, vecMulVec, Matrix.of_apply] at h1; exact mul_right_cancel₀ hc₀ h1
    let K_D1 : Submodule K (Fin 3 → K) := D₁_sub.comap ψ_0
    have hD1_D0_le1 : finrank K (↥(D₁_sub ⊓ D0_base)) ≤ 1 := by
      have hdisj01_B : D1_base ⊓ D0_base = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hM1, hM0⟩; ext r c
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM1 ⟨Pi.single r 1, rfl⟩)
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ M).mp hM0 ⟨Pi.single r 1, rfl⟩)
        have ha0 : a = 0 := by
          have hd := congrArg (fun v => v ⬝ᵥ z₁) (hb.trans ha.symm)
          rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hf01, hf11, mul_zero, mul_one] at hd
          exact hd.symm
        have h0 : M.vecMulLinear (Pi.single r 1) = 0 := by rw [← ha, ha0, zero_smul]
        simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply] using congrFun h0 c
      have hsup_le_D1 : D1_base ⊔ (D₁_sub ⊓ D0_base) ≤ D₁_sub := sup_le hD1_base_le inf_le_left
      have hdisj_sub : D1_base ⊓ (D₁_sub ⊓ D0_base) = ⊥ := by
        rw [eq_bot_iff]; rintro M ⟨hM1, _, hM0⟩; exact (Submodule.eq_bot_iff _).mp hdisj01_B M ⟨hM1, hM0⟩
      have hs := Submodule.finrank_sup_add_finrank_inf_eq D1_base (D₁_sub ⊓ D0_base)
      rw [hdisj_sub, finrank_bot, add_zero, finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₁_ne] at hs
      have hm := Submodule.finrank_mono hsup_le_D1; omega
    have hKD1_le1 : finrank K K_D1 ≤ 1 := by
      have hmap_le : K_D1.map ψ_0 ≤ D₁_sub ⊓ D0_base := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨hy, ?_⟩
        change ψ_0 y ∈ matricesInto (S := Fin 3) (Submodule.span K {f₀})
        rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
        have heq : (ψ_0 y).vecMulLinear r = (r ⬝ᵥ y) • f₀ := by
          ext c; simp [ψ_0, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Finset.sum_mul, mul_assoc]
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hfin := ((Submodule.equivMapOfInjective ψ_0 hψ_inj K_D1).finrank_eq)
      exact hfin ▸ (Submodule.finrank_mono hmap_le).trans hD1_D0_le1
    have hker_star_ge2 : 2 ≤ finrank K (coordinateHyperplane (x'₁ ᵥ* alg.U i_star)) := by
      by_cases h0 : x'₁ ᵥ* alg.U i_star = 0
      · have htop : coordinateHyperplane (x'₁ ᵥ* alg.U i_star) = ⊤ := by
          rw [eq_top_iff]; intro v _; change (x'₁ ᵥ* alg.U i_star) ⬝ᵥ v = 0; rw [h0, zero_dotProduct]
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega
      · have hh := finrank_coordinateHyperplane_add_one (x'₁ ᵥ* alg.U i_star) h0
        rw [Fintype.card_fin] at hh; omega
    obtain ⟨y₀, hy₀_ker, hy₀_not⟩ : ∃ y₀ ∈ coordinateHyperplane (x'₁ ᵥ* alg.U i_star), y₀ ∉ K_D1 := by
      by_contra! hsub
      have := Submodule.finrank_mono hsub; omega
    apply hy₀_not
    change vecMulVec y₀ f₀ ∈ D₁_sub
    have hex := alg.rotate.rotate.exact_formula (Cnorm τ).1 (vecMulVec y₀ x'₁)
    have hlhs : vecMulVec y₀ x'₁ * (Cnorm τ).1 = vecMulVec y₀ f₀ := by
      rw [vecMulVec_mul_matrix_w7]; exact congrArg (vecMulVec y₀) hτ_f0
    rw [hlhs] at hex
    let b_sum := ∑ i : I, if (i ∉ G ∧ d.α i = d.dirs G_full) then
      (trace (alg.W i * (Cnorm τ).1) * trace (alg.U i * vecMulVec y₀ x'₁)) • alg.V i else 0
    let d1_sum := ∑ i : I, if i ∈ I₁ then
      (trace (alg.W i * (Cnorm τ).1) * trace (alg.U i * vecMulVec y₀ x'₁)) • alg.V i else 0
    have hb_mem : b_sum ∈ d.B_g G_full := Submodule.sum_mem _ fun i _ => by
      split_ifs with hin
      · exact Submodule.smul_mem _ _ (by rw [d.hBg_def G_full]; exact Submodule.subset_span ⟨⟨⟨i, hin.1⟩, hin.2⟩, rfl⟩)
      · exact Submodule.zero_mem _
    have hd1_mem : d1_sum ∈ D₁_sub := Submodule.sum_mem _ fun i _ => by
      split_ifs with hi1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
      · exact Submodule.zero_mem _
    have heq_bd : vecMulVec y₀ f₀ = b_sum + d1_sum := by
      change vecMulVec y₀ f₀ = ∑ i : I, (trace (alg.W i * (Cnorm τ).1) * trace (alg.U i * vecMulVec y₀ x'₁)) • alg.V i at hex
      rw [hex]; dsimp [b_sum, d1_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hiG : i ∈ G
      · rw [if_neg (fun h => h.1 hiG), zero_add]
        rw [hG_split] at hiG
        rcases hiG with ((hi0 | hi1) | hish) | his
        · have hin1 : i ∉ I₁ := fun h => Set.disjoint_left.mp hdisj01 hi0 h
          obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
          have h0 : trace (alg.U i * vecMulVec y₀ x'₁) = 0 := by
            change vecMulVec x₀ u = alg.U i at hu
            rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct]
          simp [h0, hin1]
        · simp [hi1]
        · have hin1 : i ∉ I₁ := fun h => Set.disjoint_left.mp hdisj1s h hish
          obtain ⟨u, hu⟩ := hIsh_pure i hish
          have h0 : trace (alg.U i * vecMulVec y₀ x'₁) = 0 := by
            change vecMulVec x₀ u = alg.U i at hu
            rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct]
          simp [h0, hin1]
        · rw [Set.mem_singleton_iff.mp his]
          have hin1 : i_star ∉ I₁ := fun h => hi_star_not_vis (by rw [hR_part]; exact Or.inl (Or.inr h))
          have h0 : trace (alg.U i_star * vecMulVec y₀ x'₁) = 0 := by
            rw [trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7]; exact hy₀_ker
          simp [h0, hin1]
      · have hin1 : i ∉ I₁ := fun h => hiG (by rw [hG_split, ← hR_part]; exact Or.inl (by rw [hR_part]; exact Or.inl (Or.inr h)))
        rw [if_neg hin1, add_zero]
        by_cases hα : d.α i = d.dirs G_full
        · simp [hiG, hα]
        · have hsupp := d.hsupp G_full ⟨τ, hτ_mem⟩ ⟨i, hiG⟩ hα
          have hqj := congrFun (congrArg (fun s : d.S => (s.1 : (Gᶜ : Set I) → K)) (hprops.1 τ)) ⟨i, hiG⟩
          rw [d.hq_eval (Cnorm τ) ⟨i, hiG⟩] at hqj; rw [← hqj] at hsupp
          obtain ⟨c_i, hc_nz, hαi⟩ := d.hα_eq i hiG
          have hdot1 : (d.x₀_orth ᵥ* alg.U i) ⬝ᵥ d.y₀ = c_i := by rw [hαi, smul_dotProduct, smul_eq_mul, d.hy₀ i hiG, mul_one]
          rw [hdot1] at hsupp
          have hW0 := (mul_eq_zero.mp hsupp).resolve_left hc_nz
          simp [hW0, show ¬ (i ∉ G ∧ d.α i = d.dirs G_full) from fun h => hα h.2]
    have hb0 : b_sum = 0 := by
      have hB_in : b_sum ∈ d.B_g G_full ⊓ B01 := ⟨hb_mem, by
        have : b_sum = vecMulVec y₀ f₀ - d1_sum := by rw [heq_bd]; abel
        rw [this]; refine B01.sub_mem ?_ (hD1_sub_B01 hd1_mem)
        rw [mem_matricesInto]; rintro _ ⟨r, rfl⟩
        have heq : (vecMulVec y₀ f₀).vecMulLinear r = (r ⬝ᵥ y₀) • f₀ := by
          ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Finset.sum_mul, mul_assoc]
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩
      exact (Submodule.mem_bot K).mp (hGf_disj_B01 ▸ hB_in)
    rw [hb0, zero_add] at heq_bd
    rw [heq_bd]; exact hd1_mem
  have hd_le2 : finrank K (d.K_g G_full) ≤ 2 := by
    have hinj : Function.Injective (fun y : d.K_g G_full => (row0 y.1, row1 y.1)) := fun y₁ y₂ heq =>
      Subtype.ext (hprops.2.2.2 (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)))
    let ψ : d.K_g G_full →ₗ[K] ((d.K_g G_full).map row0 × (d.K_g G_full).map row1) :=
      { toFun := fun y => (⟨row0 y.1, ⟨y.1, y.2, rfl⟩⟩, ⟨row1 y.1, ⟨y.1, y.2, rfl⟩⟩)
        map_add' := fun _ _ => by ext <;> simp [map_add]
        map_smul' := fun _ _ => by ext <;> simp [map_smul] }
    have hψ_inj : Function.Injective ψ := fun _ _ h => hinj
      (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Subtype.val (congrArg Prod.snd h)))
    have h1 := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Module.finrank_prod] at h1; omega
  by_cases hd2 : finrank K (d.K_g G_full) = 2
  · exact ext_full_group_d2_impossible hl hF hG8 hGF d x₀ x₁ f₀ f₁ z₀ z₁
      hx₀F hx₁F hF_span hf00 hf01 hf10 hf11 hξ₀ hξ₁ G_full hGf_r3 hd2
  · let J_out : Set I := Gᶜ \ d.g_set G_full
    have hg_sub : d.g_set G_full ⊆ Gᶜ := fun i hi => by
      rw [d.hg_def G_full] at hi; exact hi.1
    have hGc13 : (Gᶜ : Set I).ncard = 13 := by
      have hs := Set.ncard_add_ncard_compl G; rw [hG8, Nat.card_eq_fintype_card, hl] at hs; omega
    have hg_le4 : (d.g_set G_full).ncard ≤ 4 := by rw [d.hg_size G_full, hGf_r3]; omega
    have hJ9 : 9 ≤ J_out.ncard := by rw [Set.ncard_sdiff hg_sub, hGc13]; omega
    have hdir_ne : d.dirs G_full ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := d.hdirs_nonempty G_full
      intro hz; have := d.hy₀ j₀.1 j₀.2; rw [hj₀, hz, zero_dotProduct] at this; exact one_ne_zero this.symm
    let F' : Submodule K (Fin 3 → K) := coordinateHyperplane (d.dirs G_full)
    have hF'2 : finrank K F' = 2 := by
      have hh := finrank_coordinateHyperplane_add_one (d.dirs G_full) hdir_ne; rw [Fintype.card_fin] at hh
      change finrank K (coordinateHyperplane (d.dirs G_full)) = 2; omega
    have hJ_in : J_out ⊆ {j : I | (alg.rotate.U j).transpose ∈ matricesInto (S := Fin 3) F'} := fun j hj =>
      d.hRg3_orth G_full hGf_r3 j hj.1 (fun heq => hj.2 (d.hg_def G_full ▸ ⟨hj.1, heq⟩))
    have hle8 := (Set.ncard_le_ncard hJ_in (Set.toFinite _)).trans
      (plane_card_le_eight_unconditional alg.rotate hl F' hF'2)
    omega

/-- Helper for `(m = 0 ∨ (3, 3, 1) ∨ (2, 3, 2))` single-row defect (`∀ i ∈ I₁, alg.V i ∈ D1_base`),
    closing directly via `W62.eight_plane_seven_single_row_B_line_contradiction`. -/
private theorem leaf2_single_row_non241_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hT_span : alg.toCoefficients.supportedTests G =
      Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)))
    (I₀ I₁ I_sh : Set I) (i_star : I)
    (hG_split : G = I₀ ∪ I₁ ∪ I_sh ∪ {i_star})
    (hR_part : alg.visibleTestLabels G = I₀ ∪ I₁ ∪ I_sh)
    (hi_star_not_vis : i_star ∉ alg.visibleTestLabels G)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hV_I₁_D1 : ∀ i ∈ I₁, alg.V i ∈ matricesInto (S := Fin 3) (Submodule.span K {f₁}))
    (hIsh_pure : ∀ i ∈ I_sh, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀) :
    False := by
  classical
  have hz₁_ne : z₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf11; exact one_ne_zero hf11.symm
  have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf00; exact one_ne_zero hf00.symm
  have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm
  have hT_sub : Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      alg.toCoefficients.supportedTests G := hT_span.ge
  let d := buildEightPlaneRegularExtData alg hl F hF G hG8 hGF
  let Cnorm := extNormMatrix d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hT_sub
  have hprops := extNormMatrix_props d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let ePair := extNormPairEquiv d x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hz₀_ne hz₁_ne
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hT_sub
  let row1 : d.S →ₗ[K] (Fin 3 → K) :=
    { toFun := fun s => x'₁ ᵥ* (Cnorm s).1
      map_add' := fun _ _ => by simp [map_add, Submodule.coe_add, Matrix.vecMul_add]
      map_smul' := fun _ _ => by simp [map_smul, Submodule.coe_smul, Matrix.vecMul_smul] }
  let D1_base : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₁})
  have hD1_dim3 : finrank K D1_base = 3 := by
    rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₁_ne]
  let ℓ : Fin 3 → K := x'₁ ᵥ* alg.U i_star
  let b_star : Matrix (Fin 3) (Fin 3) K := alg.V i_star
  let D1_star := D1_base ⊔ Submodule.span K {b_star}
  have hD1_star_le4 : finrank K D1_star ≤ 3 + 1 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq D1_base (Submodule.span K {b_star})
    have hsp1 : finrank K (Submodule.span K ({b_star} : Set (Matrix (Fin 3) (Fin 3) K))) ≤ 1 :=
      (finrank_span_le_card (R := K) _).trans (by simp)
    change finrank K (↥(D1_base ⊔ Submodule.span K {b_star})) ≤ 3 + 1; omega
  have hrow1_full_inc : ∀ g : d.G_idx, ∀ τ : d.K_g g, ∀ w : Fin 3 → K,
      vecMulVec w (row1 τ.1) ∈ d.B_g g ⊔ D1_star := fun g τ w => by
    refine ext_row_slice_inclusion_w7 d g τ (Cnorm τ.1) (hprops.1 τ.1) x'₁ ⊤ D1_star ?_ w Submodule.mem_top
    intro i hiG _ _
    rw [hG_split] at hiG
    rcases hiG with ((hi0 | hi1) | hish) | his
    · obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
      exact Or.inl (by change vecMulVec x₀ u = alg.U i at hu; rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
    · exact Or.inr (Submodule.mem_sup_left (hV_I₁_D1 i hi1))
    · obtain ⟨u, hu⟩ := hIsh_pure i hish
      exact Or.inl (by change vecMulVec x₀ u = alg.U i at hu; rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
    · rw [Set.mem_singleton_iff.mp his]; exact Or.inr (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hrow1_ker_inc : ∀ (g : d.G_idx) (τ : d.K_g g), ∀ w ∈ coordinateHyperplane ℓ,
      vecMulVec w (row1 τ.1) ∈ d.B_g g ⊔ D1_base := fun g τ w hw => by
    refine ext_row_slice_inclusion_w7 d g τ (Cnorm τ.1) (hprops.1 τ.1) x'₁ (coordinateHyperplane ℓ) D1_base ?_ w hw
    intro i hiG w' hw'
    rw [hG_split] at hiG
    rcases hiG with ((hi0 | hi1) | hish) | his
    · obtain ⟨u, hu⟩ := (hI₀_pure i hi0).1
      exact Or.inl (by change vecMulVec x₀ u = alg.U i at hu; rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
    · exact Or.inr (hV_I₁_D1 i hi1)
    · obtain ⟨u, hu⟩ := hIsh_pure i hish
      exact Or.inl (by change vecMulVec x₀ u = alg.U i at hu; rw [← hu, vecMul_vecMulVec_w7, h10, zero_smul, zero_dotProduct])
    · rw [Set.mem_singleton_iff.mp his]; exact Or.inl hw'
  have hrow1_le1 : ∀ g : d.G_idx, finrank K ((d.K_g g).map row1) ≤ 1 := fun g =>
    ext_row_proj_dim_le_one (d.K_g g) row1 z₁ f₁ hf11 (fun y => hprops.2.2.1 y.1)
      (d.B_g g) D1_star (d.r g) 1 (d.hr_def g).symm hD1_star_le4 le_sup_left (hrow1_full_inc g) (by have := d.hr_le3 g; omega)
  have hsurj1 : (⊤ : Submodule K d.S).map row1 = coordinateHyperplane z₁ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨s, _, rfl⟩; exact hprops.2.2.1 s
    · intro v hv; obtain ⟨s, hs⟩ := ePair.surjective (0, ⟨v, hv⟩)
      exact ⟨s, Submodule.mem_top, congrArg Subtype.val (congrArg Prod.snd hs)⟩
  have hdim_z1 : finrank K (coordinateHyperplane z₁) = 2 := by
    have hh := finrank_coordinateHyperplane_add_one z₁ hz₁_ne; rw [Fintype.card_fin] at hh; omega
  have hex_g1 : ∃ (g₁ : d.G_idx) (τ₁ : d.K_g g₁), row1 τ₁.1 ≠ 0 := by
    by_contra! hall0
    have hbot : (⊤ : Submodule K d.S).map row1 = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨s, _, rfl⟩; rw [← d.hproj_sum s, map_sum]
      exact Finset.sum_eq_zero fun g _ => hall0 g (d.proj g s)
    rw [hbot] at hsurj1; rw [← hsurj1, finrank_bot] at hdim_z1; omega
  obtain ⟨g₁, τ₁, hne1⟩ := hex_g1
  have hex_g2 : ∃ (g₂ : d.G_idx) (τ₂ : d.K_g g₂), row1 τ₂.1 ∉ Submodule.span K {row1 τ₁.1} := by
    by_contra! hall
    have hsub : (⊤ : Submodule K d.S).map row1 ≤ Submodule.span K {row1 τ₁.1} := by
      rintro _ ⟨s, _, rfl⟩; rw [← d.hproj_sum s, map_sum]
      exact Submodule.sum_mem _ fun g _ => hall g (d.proj g s)
    have hle1 : finrank K ((⊤ : Submodule K d.S).map row1) ≤ 1 :=
      (Submodule.finrank_mono hsub).trans ((finrank_span_le_card (R := K) _).trans (by simp))
    rw [hsurj1, hdim_z1] at hle1; omega
  obtain ⟨g₂, τ₂, hnot2⟩ := hex_g2
  have hne2 : row1 τ₂.1 ≠ 0 := fun hz => hnot2 (hz ▸ Submodule.zero_mem _)
  have hli12 : LinearIndependent K ![row1 τ₁.1, row1 τ₂.1] := by
    rw [linearIndependent_fin2]; refine ⟨hne2, fun a ha => hnot2 ?_⟩
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha; exact False.elim (hne1 ha.symm)
    · have heq : row1 τ₂.1 = a⁻¹ • row1 τ₁.1 := by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
        rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hg12_ne : g₁ ≠ g₂ := fun heq => by
    subst heq; apply hnot2
    have hsp := eq_span_singleton_of_mem_of_finrank_eq_one (by
      have hpos : 1 ≤ finrank K ((d.K_g g₁).map row1) := Nat.pos_of_ne_zero fun h0 => hne1 (by
        have m : row1 τ₁.1 ∈ (d.K_g g₁).map row1 := ⟨τ₁.1, τ₁.2, rfl⟩
        rw [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at m; exact m)
      have hle := hrow1_le1 g₁; exact le_antisymm hle hpos) (⟨τ₁.1, τ₁.2, rfl⟩ : row1 τ₁.1 ∈ (d.K_g g₁).map row1) hne1
    exact hsp ▸ ⟨τ₂.1, τ₂.2, rfl⟩
  let y₀_pick : Fin 3 → K := if hℓ : ℓ = 0 then 0 else (exists_dotProduct_eq_one ℓ hℓ).choose
  refine eight_plane_seven_single_row_B_line_contradiction z₁ f₁ hf11 ℓ y₀_pick b_star ![row1 τ₁.1, row1 τ₂.1] hli12
    (fun k => by fin_cases k <;> [exact hprops.2.2.1 τ₁.1; exact hprops.2.2.1 τ₂.1]) ?_ ?_
  · intro hℓ0
    have hker_all : ∀ g : d.G_idx, ∀ τ : d.K_g g, ∀ w : Fin 3 → K,
        vecMulVec w (row1 τ.1) ∈ d.B_g g ⊔ D1_base := fun g τ w =>
      hrow1_ker_inc g τ w (by change ℓ ⬝ᵥ w = 0; rw [hℓ0, zero_dotProduct])
    have hr3_of_ne : ∀ (g : d.G_idx) (τ : d.K_g g), row1 τ.1 ≠ 0 → d.r g = 3 := fun g τ hnz => by
      have hli_fτ : LinearIndependent K ![f₁, row1 τ.1] := by
        rw [linearIndependent_fin2]; refine ⟨hnz, fun a ha => ?_⟩
        have hd := congrArg (fun v => v ⬝ᵥ z₁) ha
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_dotProduct, smul_eq_mul, hf11,
          show row1 τ.1 ⬝ᵥ z₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ.1, mul_zero] at hd
        exact one_ne_zero hd.symm
      let W2 := matricesInto (S := Fin 3) (Submodule.span K {f₁, row1 τ.1})
      have hW2_le : W2 ≤ d.B_g g ⊔ D1_base := fun M hM => by
        have hM_rows : M = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M r) := by
          ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
        rw [hM_rows]; refine Submodule.sum_mem _ fun r _ => ?_
        have hmr : M r ∈ Submodule.span K ({f₁, row1 τ.1} : Set (Fin 3 → K)) := by
          have h' := (mem_matricesInto _ M).mp hM ⟨Pi.single r 1, rfl⟩
          have heq : M.vecMulLinear (Pi.single r 1) = M r := by
            ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
          rwa [heq] at h'
        generalize M r = m_r at hmr ⊢
        induction hmr using Submodule.span_induction with
        | mem v hv =>
          rcases hv with hvf | h2
          · rw [hvf]; refine Submodule.mem_sup_right ?_; rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
            have heq : (vecMulVec (Pi.single r (1 : K)) f₁).vecMulLinear q = (q r) • f₁ := by
              ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Pi.single_apply, smul_eq_mul]
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · rw [Set.mem_singleton_iff.mp h2]; exact hker_all g τ (Pi.single r 1)
        | zero =>
          have hz0 : vecMulVec (Pi.single r (1 : K)) (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
          rw [hz0]; exact Submodule.zero_mem _
        | add u v _ _ ih1 ih2 =>
          have : vecMulVec (Pi.single r (1 : K)) (u + v) = vecMulVec (Pi.single r (1 : K)) u + vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, mul_add]
          rw [this]; exact Submodule.add_mem _ ih1 ih2
        | smul c v _ ih =>
          have : vecMulVec (Pi.single r (1 : K)) (c • v) = c • vecMulVec (Pi.single r (1 : K)) v := by ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
          rw [this]; exact Submodule.smul_mem _ _ ih
      have hdimW : finrank K W2 = 6 := by
        rw [finrank_matricesInto, Fintype.card_fin, pair_set_eq_range_w7, finrank_span_eq_card hli_fτ]; decide
      have hm := Submodule.finrank_mono hW2_le
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) D1_base
      have := d.hr_le3 g; rw [← d.hr_def g, hD1_dim3] at hs; omega
    have hr3_1 : d.r g₁ = 3 := hr3_of_ne g₁ τ₁ hne1
    obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (d.dirs g₁) (by
      obtain ⟨j₀, hj₀⟩ := d.hdirs_nonempty g₁; intro hz; have := d.hy₀ j₀.1 j₀.2; rw [hj₀, hz, zero_dotProduct] at this; exact one_ne_zero this.symm)
    have hm := hker_all g₂ τ₂ y
    obtain ⟨b, hb, M_d, hMd, hbm⟩ := Submodule.mem_sup.mp hm
    have hP := congrArg (d.P_g g₁) hbm
    rw [map_add, d.hPg_orth g₁ g₂ hg12_ne b hb, zero_add, d.hPg_factor g₁ y (row1 τ₂.1), dotProduct_comm, hy, one_smul] at hP
    have hMd_span : d.P_g g₁ M_d ∈ Submodule.span K {d.L_g g₁ f₁} := by
      have hM_rows : M_d = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M_d r) := by ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
      rw [hM_rows, map_sum]; refine Submodule.sum_mem _ fun r _ => ?_
      have hmr_d : M_d r ∈ Submodule.span K ({f₁} : Set (Fin 3 → K)) := by
        have h' := (mem_matricesInto _ M_d).mp hMd ⟨Pi.single r 1, rfl⟩
        have heq : M_d.vecMulLinear (Pi.single r 1) = M_d r := by
          ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
        rwa [heq] at h'
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr_d
      rw [show M_d r = k • f₁ from hk.symm]
      rw [show vecMulVec (Pi.single r (1 : K)) (k • f₁) = vecMulVec (k • Pi.single r 1) f₁ from by ext a b; simp [vecMulVec]; ring, d.hPg_factor]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hL_inj : Function.Injective (d.L_g g₁) := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (d.hLg_surj g₁)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← d.hr_def g₁, hr3_1]
    have hin : row1 τ₂.1 ∈ Submodule.span K {f₁} := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP ▸ hMd_span)
      rw [← map_smul] at hc; rw [hL_inj hc.symm]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    intro k; exfalso
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hin
    have hdot : row1 τ₂.1 ⬝ᵥ z₁ = 0 := by rw [dotProduct_comm]; exact hprops.2.2.1 τ₂.1
    rw [← hc, smul_dotProduct, smul_eq_mul, hf11, mul_one] at hdot
    exact hne2 (by rw [← hc, hdot, zero_smul])
  · intro hℓ_ne
    have hy₀_dot : ℓ ⬝ᵥ y₀_pick = 1 := by
      dsimp [y₀_pick]; rw [dif_neg hℓ_ne, dotProduct_comm]
      exact (exists_dotProduct_eq_one ℓ hℓ_ne).choose_spec
    -- Show `d.r g ≤ 2` for every group active on `row1`:
    have hr_le2_act : ∀ (g : d.G_idx) (τ : d.K_g g), row1 τ.1 ≠ 0 → d.r g ≤ 2 := fun g τ hnz => by
      by_contra hgt2
      have hr3 : d.r g = 3 := by have := d.hr_le3 g; omega
      by_cases hdir_in : d.dirs g ∈ Submodule.span K {ℓ}
      · -- `W_ker ≤ (d.B_g g ⊔ D1_base) ⊓ (d.P_g g).ker`, `finrank W_ker = 4`, vs `finrank (d.B_g g ⊔ D1_base) - finrank (d.B_g g) ≤ 6 - 3 = 3`:
        let W_ker : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
          Submodule.span K {M | ∃ w ∈ coordinateHyperplane ℓ, M = vecMulVec w f₁ ∨ M = vecMulVec w (row1 τ.1)}
        have hW_le : W_ker ≤ d.B_g g ⊔ D1_base := Submodule.span_le.mpr fun M ⟨w, hw, hM⟩ => by
          rcases hM with rfl | rfl
          · refine Submodule.mem_sup_right ?_; rw [mem_matricesInto]; rintro _ ⟨q, rfl⟩
            have heq : (vecMulVec w f₁).vecMulLinear q = (q ⬝ᵥ w) • f₁ := by
              ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, vecMulVec, Finset.sum_mul, mul_assoc]
            rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · exact hrow1_ker_inc g τ w hw
        have hW_in_ker : W_ker ≤ (d.P_g g).ker := Submodule.span_le.mpr fun M ⟨w, hw, hM⟩ => by
          change d.P_g g M = 0
          have hdw : d.dirs g ⬝ᵥ w = 0 := by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdir_in
            rw [← hc, smul_dotProduct, smul_eq_mul, show ℓ ⬝ᵥ w = 0 from hw, mul_zero]
          rcases hM with rfl | rfl <;> rw [d.hPg_factor, hdw, zero_smul]
        have hW_ge4 : 4 ≤ finrank K W_ker := by
          let bℓ := Module.finBasis K (coordinateHyperplane ℓ)
          have hdimℓ : finrank K (coordinateHyperplane ℓ) = 2 := by
            have hh := finrank_coordinateHyperplane_add_one ℓ hℓ_ne; rw [Fintype.card_fin] at hh; omega
          let v4 : Fin 4 → Matrix (Fin 3) (Fin 3) K :=
            ![vecMulVec (bℓ ⟨0, by omega⟩).1 f₁, vecMulVec (bℓ ⟨1, by omega⟩).1 f₁,
              vecMulVec (bℓ ⟨0, by omega⟩).1 (row1 τ.1), vecMulVec (bℓ ⟨1, by omega⟩).1 (row1 τ.1)]
          have hv4_mem : ∀ k : Fin 4, v4 k ∈ W_ker := fun k => by
            fin_cases k
            · exact Submodule.subset_span ⟨_, (bℓ ⟨0, by omega⟩).2, Or.inl rfl⟩
            · exact Submodule.subset_span ⟨_, (bℓ ⟨1, by omega⟩).2, Or.inl rfl⟩
            · exact Submodule.subset_span ⟨_, (bℓ ⟨0, by omega⟩).2, Or.inr rfl⟩
            · exact Submodule.subset_span ⟨_, (bℓ ⟨1, by omega⟩).2, Or.inr rfl⟩
          have hv4_li : LinearIndependent K v4 := by
            rw [Fintype.linearIndependent_iff]; intro c hc
            have hleft0 : c 0 • (bℓ ⟨0, by omega⟩).1 + c 1 • (bℓ ⟨1, by omega⟩).1 = 0 := by
              have hxa := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M *ᵥ z₁) hc
              simp only [Matrix.mulVec_zero, Fin.sum_univ_four, v4, Fin.isValue, Matrix.cons_val,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_mulVec, Matrix.smul_mulVec,
                mulVec_vecMulVec_w7, hf11, show row1 τ.1 ⬝ᵥ z₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ.1,
                one_smul, zero_smul, smul_zero, add_zero, Matrix.zero_mulVec] at hxa
              exact hxa
            have hleft1 : (c 2 • (bℓ ⟨0, by omega⟩).1 + c 3 • (bℓ ⟨1, by omega⟩).1) = 0 := by
              obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hnz
              have hxa := congrArg (fun M : Matrix (Fin 3) (Fin 3) K =>
                M *ᵥ (Pi.single c₀ (1 : K) - (f₁ c₀) • z₁)) hc
              have hfz1 : f₁ ⬝ᵥ (Pi.single c₀ (1 : K) - (f₁ c₀) • z₁) = 0 := by
                simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one, hf11, sub_self]
              have hrf : row1 τ.1 ⬝ᵥ (Pi.single c₀ (1 : K) - (f₁ c₀) • z₁) = row1 τ.1 c₀ := by
                simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
                  show row1 τ.1 ⬝ᵥ z₁ = 0 from by rw [dotProduct_comm]; exact hprops.2.2.1 τ.1, mul_zero, sub_zero]
              simp only [Matrix.mulVec_zero, Fin.sum_univ_four, v4, Fin.isValue, Matrix.cons_val,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_mulVec, Matrix.smul_mulVec,
                mulVec_vecMulVec_w7, hfz1, hrf, zero_smul, smul_zero, zero_add, Matrix.zero_mulVec] at hxa
              have hsum' : row1 τ.1 c₀ • (c 2 • (bℓ ⟨0, by omega⟩).1 + c 3 • (bℓ ⟨1, by omega⟩).1) = 0 := by
                rw [← hxa]; simp only [smul_add, smul_smul, mul_comm]
              exact (smul_eq_zero.mp hsum').resolve_left hc₀
            have h0_sub : (c 0 • bℓ ⟨0, by omega⟩ + c 1 • bℓ ⟨1, by omega⟩ : coordinateHyperplane ℓ) = 0 := Subtype.ext hleft0
            have h1_sub : (c 2 • bℓ ⟨0, by omega⟩ + c 3 • bℓ ⟨1, by omega⟩ : coordinateHyperplane ℓ) = 0 := Subtype.ext hleft1
            have hrel0 := Fintype.linearIndependent_iff.mp bℓ.linearIndependent
              (fun j : Fin (finrank K (coordinateHyperplane ℓ)) => if j.1 = 0 then c 0 else if j.1 = 1 then c 1 else 0)
              (by
                have hsum : ∑ j : Fin (finrank K (coordinateHyperplane ℓ)),
                    (if j.1 = 0 then c 0 else if j.1 = 1 then c 1 else 0) • bℓ j =
                    c 0 • bℓ ⟨0, by omega⟩ + c 1 • bℓ ⟨1, by omega⟩ := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
                  have hr : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
                      (if j.1 = 0 then c 0 else if j.1 = 1 then c 1 else 0) • bℓ j = c 1 • bℓ ⟨1, by omega⟩ := by
                    rw [Finset.sum_eq_single ⟨1, by omega⟩]
                    · simp
                    · intro j hj hne; have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
                      simp [show j.1 ≠ 0 from fun h => hj0 (Fin.ext h), show j.1 ≠ 1 from fun h => hne (Fin.ext h)]
                    · intro hm; exfalso; apply hm; exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
                  rw [hr]; simp
                rw [hsum, h0_sub])
            have hrel1 := Fintype.linearIndependent_iff.mp bℓ.linearIndependent
              (fun j : Fin (finrank K (coordinateHyperplane ℓ)) => if j.1 = 0 then c 2 else if j.1 = 1 then c 3 else 0)
              (by
                have hsum : ∑ j : Fin (finrank K (coordinateHyperplane ℓ)),
                    (if j.1 = 0 then c 2 else if j.1 = 1 then c 3 else 0) • bℓ j =
                    c 2 • bℓ ⟨0, by omega⟩ + c 3 • bℓ ⟨1, by omega⟩ := by
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩)]
                  have hr : ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩,
                      (if j.1 = 0 then c 2 else if j.1 = 1 then c 3 else 0) • bℓ j = c 3 • bℓ ⟨1, by omega⟩ := by
                    rw [Finset.sum_eq_single ⟨1, by omega⟩]
                    · simp
                    · intro j hj hne; have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
                      simp [show j.1 ≠ 0 from fun h => hj0 (Fin.ext h), show j.1 ≠ 1 from fun h => hne (Fin.ext h)]
                    · intro hm; exfalso; apply hm; exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
                  rw [hr]; simp
                rw [hsum, h1_sub])
            intro k; fin_cases k
            · simpa using hrel0 ⟨0, by omega⟩
            · simpa using hrel0 ⟨1, by omega⟩
            · simpa using hrel1 ⟨0, by omega⟩
            · simpa using hrel1 ⟨1, by omega⟩
          have hsp : Submodule.span K (Set.range v4) ≤ W_ker :=
            Submodule.span_le.mpr (fun _ ⟨k, hk⟩ => hk ▸ hv4_mem k)
          have hd := Submodule.finrank_mono hsp
          rwa [finrank_span_eq_card hv4_li, Fintype.card_fin] at hd
        let φP := (d.P_g g).domRestrict (d.B_g g ⊔ D1_base)
        have hd := φP.finrank_range_add_finrank_ker
        have hrng3 : 3 ≤ finrank K φP.range := by
          have htop : (⊤ : Submodule K (d.B_g g)) ≤ φP.range := by
            rintro ⟨b, hb⟩ _; exact ⟨⟨b, Submodule.mem_sup_left hb⟩, d.hPg_self g b hb⟩
          have ht := Submodule.finrank_mono htop
          rwa [finrank_top, ← d.hr_def g, hr3] at ht
        have hker4 : 4 ≤ finrank K φP.ker := by
          have hsub : W_ker ≤ φP.ker.map (d.B_g g ⊔ D1_base).subtype := fun M hM =>
            ⟨⟨M, hW_le hM⟩, hW_in_ker hM, rfl⟩
          have hfd := ((Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) φP.ker).finrank_eq)
          exact hW_ge4.trans (hfd ▸ Submodule.finrank_mono hsub)
        have hsum_le6 := Submodule.finrank_sup_add_finrank_inf_eq (d.B_g g) D1_base
        rw [← d.hr_def g, hr3, hD1_dim3] at hsum_le6; omega
      · -- `d.dirs g ∉ span {ℓ}`: pick `y ∈ ker ℓ` with `d.dirs g ⬝ᵥ y = 1`, killing any other active `g'`:
        obtain ⟨g', τ', hg_ne', hnz'⟩ : ∃ (g' : d.G_idx) (τ' : d.K_g g'), g ≠ g' ∧ row1 τ'.1 ≠ 0 := by
          by_cases h : g = g₁
          · exact ⟨g₂, τ₂, h ▸ hg12_ne, hne2⟩
          · exact ⟨g₁, τ₁, h, hne1⟩
        have hnot_orth : ¬ coordinateHyperplane ℓ ≤ coordinateHyperplane (d.dirs g) := fun hle => by
          apply hdir_in
          have hdg_mem : d.dirs g ∈ coordinateOrthogonal (coordinateOrthogonal (Submodule.span K {ℓ})) := by
            intro w hw
            have hwℓ : w ∈ coordinateHyperplane ℓ := hw ℓ (Submodule.subset_span rfl)
            have hwd : d.dirs g ⬝ᵥ w = 0 := hle hwℓ
            change w ⬝ᵥ d.dirs g = 0; rw [dotProduct_comm]; exact hwd
          have hinv := coordinateOrthogonal_involutive (Submodule.span K ({ℓ} : Set (Fin 3 → K)))
          exact hinv ▸ hdg_mem
        have hex_y : ∃ y ∈ coordinateHyperplane ℓ, d.dirs g ⬝ᵥ y ≠ 0 := by
          by_contra! hall0; apply hnot_orth; intro y hy; exact hall0 y hy
        obtain ⟨y_raw, hy_ker, hy_nz⟩ := hex_y
        let y := (d.dirs g ⬝ᵥ y_raw)⁻¹ • y_raw
        have hy_ker' : y ∈ coordinateHyperplane ℓ := (coordinateHyperplane ℓ).smul_mem _ hy_ker
        have hy_1 : d.dirs g ⬝ᵥ y = 1 := by
          dsimp [y]; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hy_nz]
        obtain ⟨b, hb, M_d, hMd, hbm⟩ := Submodule.mem_sup.mp (hrow1_ker_inc g' τ' y hy_ker')
        have hP := congrArg (d.P_g g) hbm
        rw [map_add, d.hPg_orth g g' hg_ne' b hb, zero_add, d.hPg_factor g y (row1 τ'.1), hy_1, one_smul] at hP
        have hMd_span : d.P_g g M_d ∈ Submodule.span K {d.L_g g f₁} := by
          have hM_rows : M_d = ∑ r : Fin 3, vecMulVec (Pi.single r (1 : K)) (M_d r) := by ext a b; simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
          rw [hM_rows, map_sum]; refine Submodule.sum_mem _ fun r _ => ?_
          have hmr_d : M_d r ∈ Submodule.span K ({f₁} : Set (Fin 3 → K)) := by
            have h' := (mem_matricesInto _ M_d).mp hMd ⟨Pi.single r 1, rfl⟩
            have heq : M_d.vecMulLinear (Pi.single r 1) = M_d r := by
              ext c; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply]
            rwa [heq] at h'
          obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmr_d
          rw [show M_d r = k • f₁ from hk.symm]
          rw [show vecMulVec (Pi.single r (1 : K)) (k • f₁) = vecMulVec (k • Pi.single r 1) f₁ from by ext a b; simp [vecMulVec]; ring, d.hPg_factor]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hL_inj : Function.Injective (d.L_g g) := by
          refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (d.hLg_surj g)
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← d.hr_def g, hr3]
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP ▸ hMd_span)
        rw [← map_smul] at hc
        have heq_f : row1 τ'.1 = c • f₁ := hL_inj hc.symm
        have hdot : row1 τ'.1 ⬝ᵥ z₁ = 0 := by rw [dotProduct_comm]; exact hprops.2.2.1 τ'.1
        rw [heq_f, smul_dotProduct, smul_eq_mul, hf11, mul_one] at hdot
        exact hnz' (by rw [heq_f, hdot, zero_smul])
    refine ⟨hy₀_dot, ![d.B_g g₁, d.B_g g₂], ?_, ?_, ?_⟩
    · intro k; fin_cases k <;> [exact hr_le2_act g₁ τ₁ hne1; exact hr_le2_act g₂ τ₂ hne2]
    · intro k w hw; fin_cases k <;> [exact hrow1_ker_inc g₁ τ₁ w hw; exact hrow1_ker_inc g₂ τ₂ w hw]
    · intro k; fin_cases k
      · have h := hrow1_full_inc g₁ τ₁ y₀_pick; dsimp only [D1_star] at h; rw [sup_assoc]; exact h
      · have h := hrow1_full_inc g₂ τ₂ y₀_pick; dsimp only [D1_star] at h; rw [sup_assoc]; exact h

set_option maxHeartbeats 800000 in
/-- **Leaf 2 (`p = 7, δ = 0`, `RemainingEightPlaneExteriorSubleaves.p7_delta_zero_rk1_exterior_excluded`)**. -/
theorem eight_plane_p7_exterior_excluded_core [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv7 : (alg.visibleTestLabels G).ncard = 7)
    (hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2)
    (_hcol2 : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2)
    (hδ0 : ∀ z_star : Fin 3 → K, z_star ≠ 0 →
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
      ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) :
    False := by
  classical
  haveI : UpstreamW64Capacities K I :=
    { cross_le_seven := fun alg' hl' x₀ z₁ hx₀ hz₁ =>
        (Set.ncard_le_ncard (s := {i : I | alg'.W i ∈ crossSubspaceEp x₀ z₁})
          (t := {i : I | alg'.W i ∈ crossSubspace x₀ z₁})
          (fun _ ⟨f, g, hfg⟩ => ⟨f, g, hfg⟩) (Set.toFinite _)).trans
          (alg'.cross_subspace_capacity_le_seven hl' x₀ z₁ hx₀ hz₁)
      plane_le_eight := fun alg' hl' F' hF' =>
        plane_card_le_eight_unconditional alg' hl' F' hF'
      sub_one_length_ge_twenty_one := fun _ _ alg' =>
        alg'.length_bound_twenty_one rfl rfl rfl }
  refine alg.eight_plane_p7_S0_zero_excluded hl F hF G hG8 hGF hv7 hrow2 ?_
  intro x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star c_reg hx₀F hx₁F hF_span
    h00 h01 h10 h11 hf00 hf01 hf10 hf11 hz_ne hf0z hf1z hξ₀ hξ₁ hT_span hc_reg hc S₀ hbound hS0_cols
  have hall_z : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0 := fun C hC => by
    rw [hT_span] at hC; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hC
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_w7, mulVec_vecMulVec_w7,
      hf0z, hf1z, zero_smul, zero_smul, smul_zero, smul_zero, add_zero]
  have hV_vis_kill : ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0 := hδ0 z_star hz_ne hall_z
  have hspan_z0 : finrank K (Submodule.span K (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star)) = 0 := by
    have hbot : Submodule.span K (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star) = ⊥ := by
      rw [eq_bot_iff, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hV_vis_kill i.1 i.2
    rw [hbot, finrank_bot]
  rw [hspan_z0, add_zero] at hbound
  by_contra hS0_ne0
  have hS0_rk1 : finrank K S₀.range = 1 := by omega
  let R_vis : Set I := alg.visibleTestLabels G
  have hvan_out : ∀ i ∈ G, i ∉ R_vis →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := fun i _ hiR =>
    ⟨by by_contra h0; exact hiR ⟨_, hξ₀, h0⟩, by by_contra h1; exact hiR ⟨_, hξ₁, h1⟩⟩
  obtain ⟨S₀', _, hS0'_cols, hm1, hm2⟩ :=
    alg.regular_basis_m1_excluded_and_m2_same_V G R_vis x₀ x₁ f₀ f₁ z₀ z₁ z_star
      hf00 hf01 hf10 hf11 hf0z hf1z hz_ne hξ₀ hξ₁ hvan_out c_reg hc_reg hc x'₀ x'₁ h00 h01 h10 h11
  have hS0_eq : S₀' = S₀ := by
    apply LinearMap.ext; intro w
    have hw : w = ∑ i : R_vis, w i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hw, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]; congr 1
    ext j b; fin_cases b
    · exact (hS0'_cols i j).1.trans (hS0_cols i j).1.symm
    · exact (hS0'_cols i j).2.trans (hS0_cols i j).2.symm
  subst hS0_eq
  have hS0_ne_bot : S₀'.range ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hS0_rk1; omega
  obtain ⟨H_mat, hH_mem, hH_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0_ne_bot
  have hS0_span : S₀'.range = Submodule.span K {H_mat} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hS0_rk1 hH_mem hH_ne
  let u₀ : Fin 3 → K := fun j => H_mat j 0
  let u₁ : Fin 3 → K := fun j => H_mat j 1
  let d : R_vis → K := fun i =>
    alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
    alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
  have hcoeff_H : ∀ i : R_vis, ∃ r_i : K, S₀' (Pi.single i 1) = r_i • H_mat := fun i => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hS0_span ▸ LinearMap.mem_range_self S₀' (Pi.single i 1))
    exact ⟨a, ha.symm⟩
  have hd_iff_0 : ∀ i : R_vis, alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0 ↔ d i = 0 := fun i => by
    dsimp [d]; exact (div_eq_zero_iff.trans (or_iff_left (hc i))).symm
  have hd_iff_c : ∀ i : R_vis, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 = 0 ↔ d i = c_reg⁻¹ := fun i => by
    dsimp [d]; constructor
    · intro h0
      rw [div_eq_iff (hc i)]
      have hC : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 =
          c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 := by
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h0, zero_add, smul_eq_mul]
      rw [hC, inv_mul_cancel_left₀ hc_reg]
    · intro hc_eq
      have h1 := (div_eq_iff (hc i)).mp hc_eq
      have h2 := congrArg (· * c_reg) h1
      simp only [mul_assoc, inv_mul_cancel₀ hc_reg, mul_one, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
      field_simp [hc_reg] at h2
      linear_combination -h2
  have hdiff1 : (G \ R_vis).ncard = 1 := by
    have hs := Set.ncard_sdiff (alg.visibleTestLabels_subset G); rw [hG8, hv7] at hs; exact hs
  obtain ⟨i_star, hi_star_eq⟩ := Set.ncard_eq_one.mp hdiff1
  have hi_star_G : i_star ∈ G := (hi_star_eq ▸ Set.mem_singleton i_star).1
  have hi_star_not_vis : i_star ∉ R_vis := (hi_star_eq ▸ Set.mem_singleton i_star).2
  have hG_vis_star : G = R_vis ∪ {i_star} := by
    rw [← hi_star_eq, Set.union_diff_cancel (alg.visibleTestLabels_subset G)]
  have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h00; exact one_ne_zero h00.symm
  have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h11; exact one_ne_zero h11.symm
  have hli_x : LinearIndependent K ![x₀, x₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have c0 : c 0 = 0 := by
      have hd := congrArg (fun v => x'₀ ⬝ᵥ v) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_add, dotProduct_smul,
        smul_eq_mul, h00, h01, mul_one, mul_zero, add_zero, dotProduct_zero] at hd; exact hd
    have c1 : c 1 = 0 := by
      have hd := congrArg (fun v => x'₁ ⬝ᵥ v) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_add, dotProduct_smul,
        smul_eq_mul, h10, h11, mul_one, mul_zero, zero_add, dotProduct_zero] at hd; exact hd
    intro i; fin_cases i <;> [exact c0; exact c1]
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  have hf₁_ne : f₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf11; exact one_ne_zero hf11.symm
  -- Case split: `u₀ ≠ 0 ∧ u₁ ≠ 0` (Two-row defect) vs `u₀ = 0 ∨ u₁ = 0` (Single-row defect)!
  by_cases hboth_u : u₀ ≠ 0 ∧ u₁ ≠ 0
  · let S_fin : Finset R_vis := Finset.univ.filter fun i : R_vis => S₀' (Pi.single i 1) ≠ 0
    have hS_pos : 1 ≤ S_fin.card := by
      by_contra! h0
      have hbot : S_fin = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall0 : ∀ i : R_vis, S₀' (Pi.single i 1) = 0 := fun i =>
        not_not.mp fun hne => by
          have hmem : i ∈ (∅ : Finset R_vis) := hbot ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          simp at hmem
      have h0S : S₀' = 0 := LinearMap.ext fun w => by
        have hw : w = ∑ i : R_vis, w i • Pi.single i (1 : K) := by ext j; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
        rw [hw, map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hall0 i, smul_zero]
      have : S₀'.range = ⊥ := by rw [h0S, LinearMap.range_zero]
      rw [this, finrank_bot] at hS0_rk1; omega
    have hS_ne1 : S_fin.card ≠ 1 := fun hc1 => by
      obtain ⟨i_only, hi_eq⟩ := Finset.card_eq_one.mp hc1
      have him : i_only ∈ S_fin := by rw [hi_eq]; simp
      refine hm1 i_only (V_ne_zero_at_twenty_one alg hl i_only.1) (Finset.mem_filter.mp him).2 fun j hj => ?_
      exact not_not.mp fun hnz => hj (Finset.mem_singleton.mp (hi_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
    have hS_ge2 : 2 ≤ S_fin.card := by omega
    have hS_supp_mix : ∀ i ∈ S_fin, d i ≠ 0 ∧ d i ≠ c_reg⁻¹ := fun i hi => by
      have hne0 := (Finset.mem_filter.mp hi).2
      obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
      have hr_ne : r_i ≠ 0 := fun hz => hne0 (by rw [hr_eq, hz, zero_smul])
      refine ⟨fun hd0 => hboth_u.1 (by
        ext j; have h0 := (hS0'_cols i j).1
        change S₀' (Pi.single i 1) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j at h0
        rw [hd0, zero_mul, hr_eq] at h0
        change r_i * u₀ j = 0 at h0
        exact (mul_eq_zero.mp h0).resolve_left hr_ne), fun hdc => hboth_u.2 (by
        ext j; have h1 := (hS0'_cols i j).2
        change S₀' (Pi.single i 1) j 1 = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j at h1
        rw [hdc, sub_self, zero_mul, zero_mul, hr_eq] at h1
        change r_i * u₁ j = 0 at h1
        exact (mul_eq_zero.mp h1).resolve_left hr_ne)⟩
    let I₀ : Set I := {i ∈ R_vis | ∃ hi : i ∈ R_vis, S₀' (Pi.single ⟨i, hi⟩ 1) = 0 ∧ d ⟨i, hi⟩ = 0}
    let I₁ : Set I := {i ∈ R_vis | ∃ hi : i ∈ R_vis, S₀' (Pi.single ⟨i, hi⟩ 1) = 0 ∧ d ⟨i, hi⟩ = c_reg⁻¹}
    let S_set : Set I := {i ∈ R_vis | ∃ hi : i ∈ R_vis, S₀' (Pi.single ⟨i, hi⟩ 1) ≠ 0}
    have hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
        alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := by
      rintro i ⟨hiR, _, hS0_i, hd0⟩
      have hu1 : x'₁ ᵥ* alg.U i = 0 := by
        ext j; have h1 := (hS0'_cols ⟨i, hiR⟩ j).2
        change S₀' (Pi.single ⟨i, hiR⟩ 1) j 1 = ((d ⟨i, hiR⟩ - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i) j at h1
        rw [hS0_i, Matrix.zero_apply, hd0, zero_sub] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc_reg)) (inv_ne_zero hc_reg))
      have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
      rw [hu1] at hU; have h0v : vecMulVec x₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
      rw [h0v, add_zero] at hU
      exact ⟨⟨x'₀ ᵥ* alg.U i, hU.symm⟩, (hd_iff_0 ⟨i, hiR⟩).mpr hd0⟩
    have hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ ∧
        alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 := by
      rintro i ⟨hiR, _, hS0_i, hdc⟩
      have hu0 : x'₀ ᵥ* alg.U i = 0 := by
        ext j; have h0 := (hS0'_cols ⟨i, hiR⟩ j).1
        change S₀' (Pi.single ⟨i, hiR⟩ 1) j 0 = d ⟨i, hiR⟩ * (x'₀ ᵥ* alg.U i) j at h0
        rw [hS0_i, Matrix.zero_apply, hdc] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hc_reg)
      have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
      rw [hu0] at hU; have h0v : vecMulVec x₀ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
      rw [h0v, zero_add] at hU
      exact ⟨⟨x'₁ ᵥ* alg.U i, hU.symm⟩, (hd_iff_c ⟨i, hiR⟩).mpr hdc⟩
    have hS_mix_U : ∀ i : R_vis, i ∈ S_fin → ∃ r_i : K, r_i ≠ 0 ∧
        x'₀ ᵥ* alg.U i.1 = (r_i * (d i)⁻¹) • u₀ ∧
        x'₁ ᵥ* alg.U i.1 = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) • u₁ := fun i hi => by
      obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
      have hr_ne : r_i ≠ 0 := fun hz => (Finset.mem_filter.mp hi).2 (by rw [hr_eq, hz, zero_smul])
      obtain ⟨hd0, hdc⟩ := hS_supp_mix i hi
      refine ⟨r_i, hr_ne, ?_, ?_⟩
      · ext j; have h0 := (hS0'_cols i j).1; rw [hr_eq] at h0
        have he : r_i * u₀ j = d i * (x'₀ ᵥ* alg.U i.1) j := h0
        calc (x'₀ ᵥ* alg.U i.1) j = (d i)⁻¹ * (d i * (x'₀ ᵥ* alg.U i.1) j) := by field_simp [hd0]
          _ = (d i)⁻¹ * (r_i * u₀ j) := by rw [← he]
          _ = (r_i * (d i)⁻¹) * u₀ j := by ring
      · ext j; have h1 := (hS0'_cols i j).2; rw [hr_eq] at h1
        have hfac : (d i - c_reg⁻¹) * c_reg⁻¹ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hdc) (inv_ne_zero hc_reg)
        have he : r_i * u₁ j = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j := h1
        calc (x'₁ ᵥ* alg.U i.1) j = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) := by rw [inv_mul_cancel_left₀ hfac]
          _ = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (r_i * u₁ j) := by rw [← he]
          _ = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) * u₁ j := by ring
    -- Prove `2 ≤ I₀.ncard` and `2 ≤ I₁.ncard` from rank-3 `f₀` and `f₁` row contractions:
    have hn0_ge2 : 2 ≤ I₀.ncard := by
      let W_0 : Submodule K (Fin 3 → K) := Submodule.span K (insert u₀ ((fun i => x'₀ ᵥ* alg.U i) '' I₀))
      have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_0 := fun w _ => by
        have hex := congrArg (fun M => x'₀ ᵥ* M) (alg.rotate.exact_formula (vecMulVec z₀ w) (vecMulVec x₀ f₀))
        change x'₀ ᵥ* (vecMulVec x₀ f₀ * vecMulVec z₀ w) =
          x'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec z₀ w) * trace (alg.W i * vecMulVec x₀ f₀)) • alg.U i) at hex
        have hlhs : x'₀ ᵥ* (vecMulVec x₀ f₀ * vecMulVec z₀ w) = w := by
          rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hf00, one_smul, vecMul_vecMulVec_w7, h00, one_smul]
        rw [hlhs] at hex
        have hlin : x'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec z₀ w) * trace (alg.W i * vecMulVec x₀ f₀)) • alg.U i) =
            ∑ i : I, (trace (alg.V i * vecMulVec z₀ w) * trace (alg.W i * vecMulVec x₀ f₀)) • (x'₀ ᵥ* alg.U i) := by
          ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hiR : i ∈ R_vis
        · by_cases hiS : (⟨i, hiR⟩ : R_vis) ∈ S_fin
          · obtain ⟨r_i, _, hU0, _⟩ := hS_mix_U ⟨i, hiR⟩ hiS
            rw [hU0, smul_smul]; exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert u₀ _))
          · have hS0_i : S₀' (Pi.single ⟨i, hiR⟩ 1) = 0 := not_not.mp fun hne => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            by_cases hd0 : d ⟨i, hiR⟩ = 0
            · exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₀ ⟨i, ⟨hiR, hiR, hS0_i, hd0⟩, rfl⟩))
            · have hdc : d ⟨i, hiR⟩ = c_reg⁻¹ := by
                by_contra hne_c
                have hu0 : x'₀ ᵥ* alg.U i = 0 := by
                  ext j; have h0 := (hS0'_cols ⟨i, hiR⟩ j).1
                  change S₀' (Pi.single ⟨i, hiR⟩ 1) j 0 = d ⟨i, hiR⟩ * (x'₀ ᵥ* alg.U i) j at h0
                  rw [hS0_i, Matrix.zero_apply] at h0
                  exact (mul_eq_zero.mp h0.symm).resolve_left hd0
                have hu1 : x'₁ ᵥ* alg.U i = 0 := by
                  ext j; have h1 := (hS0'_cols ⟨i, hiR⟩ j).2
                  change S₀' (Pi.single ⟨i, hiR⟩ 1) j 1 = ((d ⟨i, hiR⟩ - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i) j at h1
                  rw [hS0_i, Matrix.zero_apply] at h1
                  exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne_c) (inv_ne_zero hc_reg))
                have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
                rw [hu0, hu1] at hU; exact U_ne_zero_at_twenty_one alg hl i (by rw [hU]; ext a b; simp [vecMulVec])
              rw [show trace (alg.W i * vecMulVec x₀ f₀) = 0 from (hd_iff_c ⟨i, hiR⟩).mpr hdc, mul_zero, zero_smul]; exact W_0.zero_mem
        · have h0 : alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 := Classical.not_not.mp fun hnz => hiR ⟨_, hξ₀, hnz⟩
          rw [show trace (alg.W i * vecMulVec x₀ f₀) = 0 from h0, mul_zero, zero_smul]; exact W_0.zero_mem
      have h3 : 3 ≤ finrank K W_0 := by
        have hm := Submodule.finrank_mono htop_le
        rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
      have hle : finrank K W_0 ≤ I₀.ncard + 1 := by
        refine (finrank_span_le_card (R := K) _).trans ?_
        rw [← Set.ncard_eq_toFinset_card']
        have h1 := Set.ncard_insert_le u₀ ((fun i => x'₀ ᵥ* alg.U i) '' I₀)
        exact h1.trans (Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1)
      omega
    have hn1_ge2 : 2 ≤ I₁.ncard := by
      let W_1 : Submodule K (Fin 3 → K) := Submodule.span K (insert u₁ ((fun i => x'₁ ᵥ* alg.U i) '' I₁))
      have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_1 := fun w _ => by
        have hex := congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula (vecMulVec z₁ w) (vecMulVec x₁ f₁))
        change x'₁ ᵥ* (vecMulVec x₁ f₁ * vecMulVec z₁ w) =
          x'₁ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec z₁ w) * trace (alg.W i * vecMulVec x₁ f₁)) • alg.U i) at hex
        have hlhs : x'₁ ᵥ* (vecMulVec x₁ f₁ * vecMulVec z₁ w) = w := by
          rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hf11, one_smul, vecMul_vecMulVec_w7, h11, one_smul]
        rw [hlhs] at hex
        have hlin : x'₁ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec z₁ w) * trace (alg.W i * vecMulVec x₁ f₁)) • alg.U i) =
            ∑ i : I, (trace (alg.V i * vecMulVec z₁ w) * trace (alg.W i * vecMulVec x₁ f₁)) • (x'₁ ᵥ* alg.U i) := by
          ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hiR : i ∈ R_vis
        · by_cases hiS : (⟨i, hiR⟩ : R_vis) ∈ S_fin
          · obtain ⟨r_i, _, _, hU1⟩ := hS_mix_U ⟨i, hiR⟩ hiS
            rw [hU1, smul_smul]; exact W_1.smul_mem _ (Submodule.subset_span (Set.mem_insert u₁ _))
          · have hS0_i : S₀' (Pi.single ⟨i, hiR⟩ 1) = 0 := not_not.mp fun hne => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            by_cases hdc : d ⟨i, hiR⟩ = c_reg⁻¹
            · exact W_1.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u₁ ⟨i, ⟨hiR, hiR, hS0_i, hdc⟩, rfl⟩))
            · have hd0 : d ⟨i, hiR⟩ = 0 := by
                by_contra hne_0
                have hu0 : x'₀ ᵥ* alg.U i = 0 := by
                  ext j; have h0 := (hS0'_cols ⟨i, hiR⟩ j).1
                  change S₀' (Pi.single ⟨i, hiR⟩ 1) j 0 = d ⟨i, hiR⟩ * (x'₀ ᵥ* alg.U i) j at h0
                  rw [hS0_i, Matrix.zero_apply] at h0
                  exact (mul_eq_zero.mp h0.symm).resolve_left hne_0
                have hu1 : x'₁ ᵥ* alg.U i = 0 := by
                  ext j; have h1 := (hS0'_cols ⟨i, hiR⟩ j).2
                  change S₀' (Pi.single ⟨i, hiR⟩ 1) j 1 = ((d ⟨i, hiR⟩ - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i) j at h1
                  rw [hS0_i, Matrix.zero_apply] at h1
                  exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hdc) (inv_ne_zero hc_reg))
                have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
                rw [hu0, hu1] at hU; exact U_ne_zero_at_twenty_one alg hl i (by rw [hU]; ext a b; simp [vecMulVec])
              rw [show trace (alg.W i * vecMulVec x₁ f₁) = 0 from (hd_iff_0 ⟨i, hiR⟩).mpr hd0, mul_zero, zero_smul]; exact W_1.zero_mem
        · have h0 : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := Classical.not_not.mp fun hnz => hiR ⟨_, hξ₁, hnz⟩
          rw [show trace (alg.W i * vecMulVec x₁ f₁) = 0 from h0, mul_zero, zero_smul]; exact W_1.zero_mem
      have h3 : 3 ≤ finrank K W_1 := by
        have hm := Submodule.finrank_mono htop_le
        rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
      have hle : finrank K W_1 ≤ I₁.ncard + 1 := by
        refine (finrank_span_le_card (R := K) _).trans ?_
        rw [← Set.ncard_eq_toFinset_card']
        have h1 := Set.ncard_insert_le u₁ ((fun i => x'₁ ᵥ* alg.U i) '' I₁)
        exact h1.trans (Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1)
      omega
    have hdisj01 : Disjoint I₀ I₁ := Set.disjoint_left.mpr fun i h0 h1 => by
      rcases h0 with ⟨_, _, _, hd0⟩; rcases h1 with ⟨_, _, _, hdc⟩
      exact inv_ne_zero hc_reg (hd0.symm.trans hdc).symm
    have hdisj0S : Disjoint I₀ S_set := Set.disjoint_left.mpr fun i h0 hS => by
      rcases h0 with ⟨_, _, h0z, _⟩; rcases hS with ⟨_, _, hne⟩; exact hne h0z
    have hdisj1S : Disjoint I₁ S_set := Set.disjoint_left.mpr fun i h1 hS => by
      rcases h1 with ⟨_, _, h0z, _⟩; rcases hS with ⟨_, _, hne⟩; exact hne h0z
    have hR_part : R_vis = I₀ ∪ I₁ ∪ S_set := by
      ext i; constructor
      · intro hiR
        by_cases hS : S₀' (Pi.single ⟨i, hiR⟩ 1) = 0
        · by_cases hd0 : d ⟨i, hiR⟩ = 0
          · exact Or.inl (Or.inl ⟨hiR, hiR, hS, hd0⟩)
          · have hdc : d ⟨i, hiR⟩ = c_reg⁻¹ := by
              by_contra hne_c
              have hu0 : x'₀ ᵥ* alg.U i = 0 := by
                ext j; have h0 := (hS0'_cols ⟨i, hiR⟩ j).1
                change S₀' (Pi.single ⟨i, hiR⟩ 1) j 0 = d ⟨i, hiR⟩ * (x'₀ ᵥ* alg.U i) j at h0
                rw [hS, Matrix.zero_apply] at h0
                exact (mul_eq_zero.mp h0.symm).resolve_left hd0
              have hu1 : x'₁ ᵥ* alg.U i = 0 := by
                ext j; have h1 := (hS0'_cols ⟨i, hiR⟩ j).2
                change S₀' (Pi.single ⟨i, hiR⟩ 1) j 1 = ((d ⟨i, hiR⟩ - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i) j at h1
                rw [hS, Matrix.zero_apply] at h1
                exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne_c) (inv_ne_zero hc_reg))
              have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
              rw [hu0, hu1] at hU; exact U_ne_zero_at_twenty_one alg hl i (by rw [hU]; ext a b; simp [vecMulVec])
            exact Or.inl (Or.inr ⟨hiR, hiR, hS, hdc⟩)
        · exact Or.inr ⟨hiR, hiR, hS⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have hS_ncard : S_set.ncard = S_fin.card := by
      let S_fin_I : Finset I := S_fin.image Subtype.val
      have hS_eq_coe : S_set = (S_fin_I : Set I) := by
        ext i; simp only [S_set, S_fin_I, S_fin, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        constructor
        · rintro ⟨hiR, _, hne⟩; exact ⟨⟨i, hiR⟩, hne, rfl⟩
        · rintro ⟨⟨j, hjR⟩, hne, rfl⟩; exact ⟨hjR, hjR, hne⟩
      rw [hS_eq_coe, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.coe_injective]
    have hsum7 : I₀.ncard + I₁.ncard + S_fin.card = 7 := by
      have h1 := Set.ncard_union_eq (Disjoint.union_left hdisj0S hdisj1S) (Set.toFinite (I₀ ∪ I₁)) (Set.toFinite S_set)
      have h2 := Set.ncard_union_eq hdisj01 (Set.toFinite I₀) (Set.toFinite I₁)
      rw [← hR_part, hv7] at h1; rw [h1, h2, hS_ncard]
    have hS23 : S_fin.card = 2 ∨ (S_fin.card = 3 ∧ I₀.ncard = 2 ∧ I₁.ncard = 2) := by omega
    rcases hS23 with hm2_card | ⟨hm3_card, hn0_2, hn1_2⟩
    · obtain ⟨i₁, i₂, hne12_sub, hS_pair⟩ := Finset.card_eq_two.mp hm2_card
      have hi₁_mem : i₁ ∈ S_fin := hS_pair ▸ Finset.mem_insert_self i₁ {i₂}
      have hi₂_mem : i₂ ∈ S_fin := by rw [hS_pair]; simp
      obtain ⟨r₁, hr₁_eq⟩ := hcoeff_H i₁
      obtain ⟨r₂, hr₂_eq⟩ := hcoeff_H i₂
      have hr₁_ne : r₁ ≠ 0 := fun hz => (Finset.mem_filter.mp hi₁_mem).2 (by rw [hr₁_eq, hz, zero_smul])
      have hr₂_ne : r₂ ≠ 0 := fun hz => (Finset.mem_filter.mp hi₂_mem).2 (by rw [hr₂_eq, hz, zero_smul])
      have hS₂_rel : S₀' (Pi.single i₂ 1) = (-( -(r₂ * r₁⁻¹))) • S₀' (Pi.single i₁ 1) := by
        rw [neg_neg, hr₁_eq, hr₂_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hr₁_ne, mul_one]
      obtain ⟨c, _, hcV⟩ := hm2 i₁ i₂ (-(r₂ * r₁⁻¹)) hne12_sub (neg_ne_zero.mpr (mul_ne_zero hr₂_ne (inv_ne_zero hr₁_ne)))
        (Finset.mem_filter.mp hi₁_mem).2 hS₂_rel fun j hj1 hj2 =>
          not_not.mp fun hnz => by
            have hjS : j ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩
            rw [hS_pair] at hjS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjS
            exact hjS.elim hj1 hj2
      obtain ⟨r₁', _, hU1_0, hU1_1⟩ := hS_mix_U i₁ hi₁_mem
      obtain ⟨r₂', _, hU2_0, hU2_1⟩ := hS_mix_U i₂ hi₂_mem
      have hU1_eq := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i₁.1) (hGF i₁.1 (alg.visibleTestLabels_subset G i₁.2))
      have hU2_eq := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U i₂.1) (hGF i₂.1 (alg.visibleTestLabels_subset G i₂.2))
      rw [hU1_0, hU1_1] at hU1_eq; rw [hU2_0, hU2_1] at hU2_eq
      have hS_pair_set : S_set = {i₁.1, i₂.1} := by
        ext x; constructor
        · rintro ⟨hxR, _, hne⟩
          have hxS : (⟨x, hxR⟩ : R_vis) ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hS_pair] at hxS; rcases Finset.mem_insert.mp hxS with heq | heq
          · exact Or.inl (congrArg Subtype.val heq)
          · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp heq))
        · rintro (rfl | hx2)
          · exact ⟨i₁.2, i₁.2, (Finset.mem_filter.mp hi₁_mem).2⟩
          · rw [Set.mem_singleton_iff.mp hx2]; exact ⟨i₂.2, i₂.2, (Finset.mem_filter.mp hi₂_mem).2⟩
      obtain ⟨alg', hGF', hT', hv6'⟩ := alg.eight_plane_p7_two_row_m2_reduction_actual hl F hF
        G I₀ I₁ i₁.1 i₂.1 i_star hG8 hGF hv7
        x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ u₀ u₁ hx₀F hx₁F hF_span h00 h01 h10 h11 hf00 hf01 hf10 hf11 hξ₀ hξ₁ hT_span
        (fun h => hne12_sub (Subtype.ext h)) i₁.2 i₂.2 (hR_part.trans (by rw [hS_pair_set])) hG_vis_star hi_star_not_vis
        hdisj01 (fun h => Set.disjoint_left.mp hdisj0S h (hS_pair_set ▸ Set.mem_insert i₁.1 _))
        (fun h => Set.disjoint_left.mp hdisj1S h (hS_pair_set ▸ Set.mem_insert i₁.1 _))
        (fun h => Set.disjoint_left.mp hdisj0S h (hS_pair_set ▸ Set.mem_insert_of_mem _ (Set.mem_singleton i₂.1)))
        (fun h => Set.disjoint_left.mp hdisj1S h (hS_pair_set ▸ Set.mem_insert_of_mem _ (Set.mem_singleton i₂.1)))
        (by omega) (fun i hi => (hI₀_pure i hi).1) (fun i hi => (hI₁_pure i hi).1)
        c (r₁' * (d i₁)⁻¹) (r₁' * ((d i₁ - c_reg⁻¹) * c_reg⁻¹)⁻¹)
        (r₂' * (d i₂)⁻¹) (r₂' * ((d i₂ - c_reg⁻¹) * c_reg⁻¹)⁻¹) hcV
        (by rw [hU1_eq]; ext r c'; simp [vecMulVec, smul_eq_mul]; ring)
        (by rw [hU2_eq]; ext r c'; simp [vecMulVec, smul_eq_mul]; ring)
      exact eight_plane_p6_exterior_excluded_core alg' hl F hF G hG8 hGF' hv6'
    · -- `m = 3, n₀ = 2, n₁ = 2`:
      let e3 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm3_card] : Fintype.card S_fin = 3)).symm
      let idx : Fin 3 → I := fun k => (e3 k).1.1
      have hidx_inj : Function.Injective idx := fun a b h => e3.injective (Subtype.ext (Subtype.ext h))
      have hidx_vis : ∀ k, idx k ∈ R_vis := fun k => (e3 k).1.2
      have hidx_G : ∀ k, idx k ∈ G := fun k => alg.visibleTestLabels_subset G (hidx_vis k)
      have hidx_not0 : ∀ k, idx k ∉ I₀ := fun k h => by
        rcases h with ⟨_, _, h0, _⟩; exact (Finset.mem_filter.mp (e3 k).2).2 h0
      have hidx_not1 : ∀ k, idx k ∉ I₁ := fun k h => by
        rcases h with ⟨_, _, h0, _⟩; exact (Finset.mem_filter.mp (e3 k).2).2 h0
      have hrest_hid : ∀ i ∈ G, i ∉ I₀ → i ∉ I₁ → (∀ k, idx k ≠ i) →
          alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
          alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := fun i hiG hn0 hn1 hnot_k => by
        by_cases hiR : i ∈ R_vis
        · have him : (⟨i, hiR⟩ : R_vis) ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
            rw [hR_part] at hiR
            rcases hiR with (hi0 | hi1) | ⟨_, _, hne⟩
            · exact hn0 hi0
            · exact hn1 hi1
            · exact hne h0⟩
          exfalso; exact hnot_k (e3.symm ⟨⟨i, hiR⟩, him⟩) (by simp [idx])
        · exact hvan_out i hiG hiR
      let lam0 : Fin 3 → K := fun k => (hS_mix_U (e3 k).1 (e3 k).2).choose * (d (e3 k).1)⁻¹
      let lam1 : Fin 3 → K := fun k => (hS_mix_U (e3 k).1 (e3 k).2).choose * ((d (e3 k).1 - c_reg⁻¹) * c_reg⁻¹)⁻¹
      have hU_mix : ∀ k : Fin 3,
          alg.U (idx k) = vecMulVec x₀ (lam0 k • u₀) + vecMulVec x₁ (lam1 k • u₁) := fun k => by
        have hspec := (hS_mix_U (e3 k).1 (e3 k).2).choose_spec
        have hU := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11 (alg.U (idx k)) (hGF (idx k) (hidx_G k))
        have h1 : x'₀ ᵥ* alg.U (idx k) = lam0 k • u₀ := hspec.2.1
        have h2 : x'₁ ᵥ* alg.U (idx k) = lam1 k • u₁ := hspec.2.2
        rw [h1, h2] at hU; exact hU
      obtain ⟨alg', _, hGF', _, hv6', _, _⟩ := alg.eight_plane_p7_m3_rank_one_reduction_actual G I₀ I₁ F hGF hv7
        x₀ x₁ f₀ f₁ u₀ u₁ hx₀F hx₁F hli_x hf₀_ne hf₁_ne hboth_u.1 hboth_u.2 hξ₀ hξ₁ hT_span
        (fun i hi => alg.visibleTestLabels_subset G hi.1) (fun i hi => alg.visibleTestLabels_subset G hi.1)
        hn0_2 hn1_2 hI₀_pure hI₁_pure idx hidx_inj hidx_G hidx_vis hidx_not0 hidx_not1 hrest_hid lam0 lam1 hU_mix
      exact eight_plane_p6_exterior_excluded_core alg' hl F hF G hG8 hGF' hv6'
  · -- SINGLE-ROW DEFECT (`u₀ = 0 ∨ u₁ = 0`):
    have hsing_wlog : ∀ (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K) (u₀_row : Fin 3 → K),
        x₀ ∈ F → x₁ ∈ F → F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) →
        x'₀ ⬝ᵥ x₀ = 1 → x'₀ ⬝ᵥ x₁ = 0 → x'₁ ⬝ᵥ x₀ = 0 → x'₁ ⬝ᵥ x₁ = 1 →
        f₀ ⬝ᵥ z₀ = 1 → f₀ ⬝ᵥ z₁ = 0 → f₁ ⬝ᵥ z₀ = 0 → f₁ ⬝ᵥ z₁ = 1 →
        f₀ ⬝ᵥ z_star = 0 → f₁ ⬝ᵥ z_star = 0 →
        vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G →
        vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G →
        alg.toCoefficients.supportedTests G =
          Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) →
        u₀_row ≠ 0 →
        (∀ i : R_vis, x'₁ ᵥ* alg.U i.1 ≠ 0 → alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 = 0) →
        (∀ i : R_vis, alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0 → x'₁ ᵥ* alg.U i.1 = 0) →
        (∀ i : R_vis, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 ≠ 0 →
          alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 ≠ 0 → x'₀ ᵥ* alg.U i.1 ∈ Submodule.span K {u₀_row}) →
        (∀ i : R_vis, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 = 0 → x'₀ ᵥ* alg.U i.1 ∈ Submodule.span K {u₀_row}) →
        False := by
      intro sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ su₀ hsx0F hsx1F hsF_span
        hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsf0z hsf1z hsξ0 hsξ1 hsT_span hsu0_ne
        h_u1_kill_g0 h_g1_0_kill_u1 h_sh_u0 h_g0_0_u0
      have hsx₀_ne : sx₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hs00; exact one_ne_zero hs00.symm
      have hsx₁_ne : sx₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hs11; exact one_ne_zero hs11.symm
      have hsf₀_ne : sf₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hsf00; exact one_ne_zero hsf00.symm
      have hsf₁_ne : sf₁ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hsf11; exact one_ne_zero hsf11.symm
      let I₀ : Set I := {i ∈ R_vis | alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0}
      let I₁ : Set I := {i ∈ R_vis | alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0}
      let I_sh : Set I := {i ∈ R_vis | alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i ≠ 0 ∧
        alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i ≠ 0}
      have hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) sx₀ ∧
          alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0 := fun i ⟨hiR, h1_0⟩ => by
        have hu1 := h_g1_0_kill_u1 ⟨i, hiR⟩ h1_0
        have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le hs00 hs01 hs10 hs11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
        rw [hu1] at hU; have h0v : vecMulVec sx₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
        rw [h0v, add_zero] at hU; exact ⟨⟨sx'₀ ᵥ* alg.U i, hU.symm⟩, h1_0⟩
      have hIsh_pure : ∀ i ∈ I_sh, alg.U i ∈ fixedColumnSpace (Q := Fin 3) sx₀ := fun i ⟨hiR, h0_ne, _⟩ => by
        have hu1 : sx'₁ ᵥ* alg.U i = 0 := by by_contra hnz; exact h0_ne (h_u1_kill_g0 ⟨i, hiR⟩ hnz)
        have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le hs00 hs01 hs10 hs11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hiR))
        rw [hu1] at hU; have h0v : vecMulVec sx₁ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
        rw [h0v, add_zero] at hU; exact ⟨sx'₀ ᵥ* alg.U i, hU.symm⟩
      have hdisj01 : Disjoint I₀ I₁ := Set.disjoint_left.mpr fun i ⟨hiR, h1_0⟩ ⟨_, h0_0⟩ => by
        rcases (⟨hiR, h1_0⟩ : i ∈ I₀).1 with ⟨C, hC, hnz⟩
        rw [hsT_span] at hC; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hC
        apply hnz; rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h0_0, h1_0]; simp
      have hdisj0s : Disjoint I₀ I_sh := Set.disjoint_left.mpr fun i ⟨_, h1_0⟩ ⟨_, _, h1_ne⟩ => h1_ne h1_0
      have hdisj1s : Disjoint I₁ I_sh := Set.disjoint_left.mpr fun i ⟨_, h0_0⟩ ⟨_, h0_ne, _⟩ => h0_ne h0_0
      have hR_part : R_vis = I₀ ∪ I₁ ∪ I_sh := by
        ext i; constructor
        · intro hiR
          by_cases h1 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0
          · exact Or.inl (Or.inl ⟨hiR, h1⟩)
          · by_cases h0 : alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0
            · exact Or.inl (Or.inr ⟨hiR, h0⟩)
            · exact Or.inr ⟨hiR, h0, h1⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      have hG_split : G = I₀ ∪ I₁ ∪ I_sh ∪ {i_star} := by rw [← hR_part, hG_vis_star]
      have hn0_ge2 : 2 ≤ I₀.ncard := by
        let W_0 : Submodule K (Fin 3 → K) := Submodule.span K (insert su₀ ((fun i => sx'₀ ᵥ* alg.U i) '' I₀))
        have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_0 := fun w _ => by
          have hex := congrArg (fun M => sx'₀ ᵥ* M) (alg.rotate.exact_formula (vecMulVec sz₀ w) (vecMulVec sx₀ sf₀))
          change sx'₀ ᵥ* (vecMulVec sx₀ sf₀ * vecMulVec sz₀ w) =
            sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec sz₀ w) * trace (alg.W i * vecMulVec sx₀ sf₀)) • alg.U i) at hex
          have hlhs : sx'₀ ᵥ* (vecMulVec sx₀ sf₀ * vecMulVec sz₀ w) = w := by
            rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hsf00, one_smul, vecMul_vecMulVec_w7, hs00, one_smul]
          rw [hlhs] at hex
          have hlin : sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec sz₀ w) * trace (alg.W i * vecMulVec sx₀ sf₀)) • alg.U i) =
              ∑ i : I, (trace (alg.V i * vecMulVec sz₀ w) * trace (alg.W i * vecMulVec sx₀ sf₀)) • (sx'₀ ᵥ* alg.U i) := by
            ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hlin] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
          by_cases hiR : i ∈ R_vis
          · by_cases h1 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0
            · exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem su₀ ⟨i, ⟨hiR, h1⟩, rfl⟩))
            · by_cases h0 : alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0
              · rw [show trace (alg.W i * vecMulVec sx₀ sf₀) = 0 from h0, mul_zero, zero_smul]; exact W_0.zero_mem
              · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h_sh_u0 ⟨i, hiR⟩ h0 h1)
                rw [← hc, smul_smul]; exact W_0.smul_mem _ (Submodule.subset_span (Set.mem_insert su₀ _))
          · have h0 : alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0 := Classical.not_not.mp fun hnz => hiR ⟨_, hsξ0, hnz⟩
            rw [show trace (alg.W i * vecMulVec sx₀ sf₀) = 0 from h0, mul_zero, zero_smul]; exact W_0.zero_mem
        have h3 : 3 ≤ finrank K W_0 := by
          have hm := Submodule.finrank_mono htop_le; rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
        have hle : finrank K W_0 ≤ I₀.ncard + 1 := (finrank_span_le_card (R := K) _).trans (by
          rw [← Set.ncard_eq_toFinset_card']
          exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) 1))
        omega
      have hn1_ge3 : 3 ≤ I₁.ncard := by
        let W_1 : Submodule K (Fin 3 → K) := Submodule.span K ((fun i => sx'₁ ᵥ* alg.U i) '' I₁)
        have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_1 := fun w _ => by
          have hex := congrArg (fun M => sx'₁ ᵥ* M) (alg.rotate.exact_formula (vecMulVec sz₁ w) (vecMulVec sx₁ sf₁))
          change sx'₁ ᵥ* (vecMulVec sx₁ sf₁ * vecMulVec sz₁ w) =
            sx'₁ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec sz₁ w) * trace (alg.W i * vecMulVec sx₁ sf₁)) • alg.U i) at hex
          have hlhs : sx'₁ ᵥ* (vecMulVec sx₁ sf₁ * vecMulVec sz₁ w) = w := by
            rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hsf11, one_smul, vecMul_vecMulVec_w7, hs11, one_smul]
          rw [hlhs] at hex
          have hlin : sx'₁ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec sz₁ w) * trace (alg.W i * vecMulVec sx₁ sf₁)) • alg.U i) =
              ∑ i : I, (trace (alg.V i * vecMulVec sz₁ w) * trace (alg.W i * vecMulVec sx₁ sf₁)) • (sx'₁ ᵥ* alg.U i) := by
            ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [hlin] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
          by_cases hiR : i ∈ R_vis
          · by_cases h0 : alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0
            · exact W_1.smul_mem _ (Submodule.subset_span ⟨i, ⟨hiR, h0⟩, rfl⟩)
            · by_cases h1 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0
              · rw [show trace (alg.W i * vecMulVec sx₁ sf₁) = 0 from h1, mul_zero, zero_smul]; exact W_1.zero_mem
              · obtain ⟨u, hu⟩ := hIsh_pure i ⟨hiR, h0, h1⟩
                have hu1 : sx'₁ ᵥ* alg.U i = 0 := by
                  change vecMulVec sx₀ u = alg.U i at hu
                  rw [← hu, vecMul_vecMulVec_w7, hs10, zero_smul]
                rw [hu1, smul_zero]; exact W_1.zero_mem
          · have h0 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0 := Classical.not_not.mp fun hnz => hiR ⟨_, hsξ1, hnz⟩
            rw [show trace (alg.W i * vecMulVec sx₁ sf₁) = 0 from h0, mul_zero, zero_smul]; exact W_1.zero_mem
        have h3 : 3 ≤ finrank K W_1 := by
          have hm := Submodule.finrank_mono htop_le; rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
        have hle : finrank K W_1 ≤ I₁.ncard := (finrank_span_le_card (R := K) _).trans (by
          rw [← Set.ncard_eq_toFinset_card']; exact Set.ncard_image_le (Set.toFinite _))
        omega
      have hsum7 : I₀.ncard + I₁.ncard + I_sh.ncard = 7 := by
        have h1 := Set.ncard_union_eq (Disjoint.union_left hdisj0s hdisj1s) (Set.toFinite (I₀ ∪ I₁)) (Set.toFinite I_sh)
        have h2 := Set.ncard_union_eq hdisj01 (Set.toFinite I₀) (Set.toFinite I₁)
        rw [← hR_part, hv7] at h1; rw [h1, h2]
      have hcases : (I_sh.ncard = 1 ∧ I₀.ncard = 2 ∧ I₁.ncard = 4) ∨
          (I_sh.ncard = 0 ∨ (I_sh.ncard = 1 ∧ I₀.ncard = 3 ∧ I₁.ncard = 3) ∨
           (I_sh.ncard = 2 ∧ I₀.ncard = 2 ∧ I₁.ncard = 3)) := by omega
      rcases hcases with ⟨hsh1, hn0_2, hn1_4⟩ | h_non241
      · exact leaf2_single_row_241_excluded alg hl F hF G hG8 hGF sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ z_star
          hsx0F hsx1F hsF_span hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hz_ne hsf0z hsf1z hsξ0 hsξ1 hsT_span
          I₀ I₁ I_sh i_star hG_split hR_part hdisj01 hdisj0s hdisj1s hi_star_not_vis hn0_2 hn1_4 hsh1
          hI₀_pure (fun i hi => hi.2) hIsh_pure ⟨su₀, fun i hi => h_g0_0_u0 ⟨i, hi.1⟩ hi.2⟩ hV_vis_kill
      · -- In `h_non241`, prove `∀ i ∈ I₁, alg.V i ∈ D1_base`:
        have hD1_base_le : matricesInto (S := Fin 3) (Submodule.span K {sf₁}) ≤ Submodule.span K (alg.V '' I₁) := by
          intro B hB
          obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hsf₁_ne
          have hM_eq : ∃ v : Fin 3 → K, B = vecMulVec v sf₁ := by
            refine ⟨fun r => B r c₀ * (sf₁ c₀)⁻¹, ?_⟩; ext r c
            have hr : B.vecMulLinear (Pi.single r 1) ∈ Submodule.span K ({sf₁} : Set (Fin 3 → K)) :=
              (mem_matricesInto _ B).mp hB ⟨Pi.single r 1, rfl⟩
            obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hr
            have hrc : ∀ j, B r j = k * sf₁ j := fun j => by
              simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, smul_eq_mul] using (congrFun hk j).symm
            calc B r c = k * sf₁ c := hrc c
              _ = (B r c₀ * (sf₁ c₀)⁻¹) * sf₁ c := by rw [hrc c₀, mul_assoc k, mul_inv_cancel₀ hc₀, mul_one]
          obtain ⟨v, rfl⟩ := hM_eq
          have hex := alg.rotate.rotate.exact_formula (vecMulVec sx₁ sf₁) (vecMulVec v sx'₁)
          have hlhs : vecMulVec v sx'₁ * vecMulVec sx₁ sf₁ = vecMulVec v sf₁ := by
            rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs11, one_smul]
          rw [hlhs] at hex
          change vecMulVec v sf₁ = ∑ i : I, (trace (alg.W i * vecMulVec sx₁ sf₁) * trace (alg.U i * vecMulVec v sx'₁)) • alg.V i at hex
          rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
          by_cases hiG : i ∈ G
          · rw [hG_split] at hiG
            rcases hiG with ((hi0 | hi1) | hish) | his
            · rw [show trace (alg.W i * vecMulVec sx₁ sf₁) = 0 from (hI₀_pure i hi0).2, zero_mul, zero_smul]; exact Submodule.zero_mem _
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
            · obtain ⟨u, hu⟩ := hIsh_pure i hish
              have h0 : trace (alg.U i * vecMulVec v sx'₁) = 0 := by
                change vecMulVec sx₀ u = alg.U i at hu
                rw [← hu, trace_mul_vecMulVec_w7, dotProduct_mulVec_eq_vecMul_w7, vecMul_vecMulVec_w7, hs10, zero_smul, zero_dotProduct]
              rw [h0, mul_zero, zero_smul]; exact Submodule.zero_mem _
            · have hnot : i ∉ R_vis := (Set.mem_singleton_iff.mp his) ▸ hi_star_not_vis
              have h0 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0 := Classical.not_not.mp fun hnz => hnot ⟨_, hsξ1, hnz⟩
              rw [show trace (alg.W i * vecMulVec sx₁ sf₁) = 0 from h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
          · have h0 : trace (alg.W i * vecMulVec sx₁ sf₁) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hsξ1 i hiG
            rw [h0, zero_mul, zero_smul]; exact Submodule.zero_mem _
        have hV_I₁_D1 : ∀ i ∈ I₁, alg.V i ∈ matricesInto (S := Fin 3) (Submodule.span K {sf₁}) := by
          have hdim_sub : finrank K (Submodule.span K (alg.V '' I₁)) ≤ 3 := by
            rcases h_non241 with hsh0 | ⟨_, _, hn1_3⟩ | ⟨_, _, hn1_3⟩
            · by_cases hn1_3 : I₁.ncard = 3
              · exact (finrank_span_le_card (R := K) _).trans (by
                  rw [← Set.ncard_eq_toFinset_card']; exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [hn1_3]))
              · have hsh_empty : I_sh = ∅ := Set.ncard_eq_zero (Set.toFinite I_sh) |>.mp hsh0
                have hn0_ge3 : 3 ≤ I₀.ncard := by
                  let W_0' : Submodule K (Fin 3 → K) := Submodule.span K ((fun i => sx'₀ ᵥ* alg.U i) '' I₀)
                  have htop_le : (⊤ : Submodule K (Fin 3 → K)) ≤ W_0' := fun w _ => by
                    have hex := congrArg (fun M => sx'₀ ᵥ* M) (alg.rotate.exact_formula (vecMulVec sz₀ w) (vecMulVec sx₀ sf₀))
                    change sx'₀ ᵥ* (vecMulVec sx₀ sf₀ * vecMulVec sz₀ w) =
                      sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec sz₀ w) * trace (alg.W i * vecMulVec sx₀ sf₀)) • alg.U i) at hex
                    have hlhs : sx'₀ ᵥ* (vecMulVec sx₀ sf₀ * vecMulVec sz₀ w) = w := by
                      rw [matrix_mul_vecMulVec_w7, mulVec_vecMulVec_w7, hsf00, one_smul, vecMul_vecMulVec_w7, hs00, one_smul]
                    rw [hlhs] at hex
                    have hlin : sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * vecMulVec sz₀ w) * trace (alg.W i * vecMulVec sx₀ sf₀)) • alg.U i) =
                        ∑ i : I, (trace (alg.V i * vecMulVec sz₀ w) * trace (alg.W i * vecMulVec sx₀ sf₀)) • (sx'₀ ᵥ* alg.U i) := by
                      ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                    rw [hlin] at hex; rw [hex]; refine Submodule.sum_mem _ fun i _ => ?_
                    by_cases hiR : i ∈ R_vis
                    · by_cases h1 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0
                      · exact W_0'.smul_mem _ (Submodule.subset_span ⟨i, ⟨hiR, h1⟩, rfl⟩)
                      · by_cases h0 : alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0
                        · rw [show trace (alg.W i * vecMulVec sx₀ sf₀) = 0 from h0, mul_zero, zero_smul]; exact W_0'.zero_mem
                        · have : i ∈ I_sh := ⟨hiR, h0, h1⟩; rw [hsh_empty] at this; exact this.elim
                    · have h0 : alg.toCoefficients.gamma (vecMulVec sx₀ sf₀) i = 0 := Classical.not_not.mp fun hnz => hiR ⟨_, hsξ0, hnz⟩
                      rw [show trace (alg.W i * vecMulVec sx₀ sf₀) = 0 from h0, mul_zero, zero_smul]; exact W_0'.zero_mem
                  have h3 : 3 ≤ finrank K W_0' := by
                    have hm := Submodule.finrank_mono htop_le; rwa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hm
                  have hle : finrank K W_0' ≤ I₀.ncard := (finrank_span_le_card (R := K) _).trans (by
                    rw [← Set.ncard_eq_toFinset_card']; exact Set.ncard_image_le (Set.toFinite _))
                  omega
                have hn0_3 : I₀.ncard = 3 := by omega
                have hn1_4 : I₁.ncard = 4 := by omega
                -- At least one `i₁ ∈ I₁` has `sx'₀ ᵥ* alg.U i₁ ≠ 0` (else `(3, 4)` pure short!), yielding nontrivial `V`-relation:
                have hex_nz : ∃ i₁ ∈ I₁, sx'₀ ᵥ* alg.U i₁ ≠ 0 := by
                  by_contra! hall0
                  exact alg.eight_plane_seven_pure_short_actual hl F hF G I₀ I₁ i_star hG8 hGF
                    sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁ hsx0F hsx1F hsF_span hs00 hs01 hs10 hs11 hsf00 hsf10
                    hsξ0 hsξ1 hsT_span (by rw [hG_split, hsh_empty]; simp) hdisj01
                    (fun h => hi_star_not_vis (by rw [hR_part]; exact Or.inl (Or.inl h)))
                    (fun h => hi_star_not_vis (by rw [hR_part]; exact Or.inl (Or.inr h)))
                    hn0_3 hn1_4 (fun i hi => (hI₀_pure i hi).1) (fun i hi => by
                      have hU := matrix_eq_two_row_vecMulVec F sx₀ sx₁ sx'₀ sx'₁ hsF_span.le hs00 hs01 hs10 hs11 (alg.U i) (hGF i (alg.visibleTestLabels_subset G hi.1))
                      rw [hall0 i hi] at hU; have h0v : vecMulVec sx₀ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
                      rw [h0v, zero_add] at hU; exact ⟨sx'₁ ᵥ* alg.U i, hU.symm⟩)
                    (Classical.not_not.mp fun hnz => hi_star_not_vis ⟨_, hsξ0, hnz⟩)
                obtain ⟨i₁, hi1_mem, hi1_u0⟩ := hex_nz
                have hspan_i1 : ∀ i : I₁, ∃ c : K, c • su₀ = sx'₀ ᵥ* alg.U i.1 :=
                  fun i => Submodule.mem_span_singleton.mp (h_g0_0_u0 ⟨i.1, i.2.1⟩ i.2.2)
                let c_v : I₁ → K := fun i =>
                  (hspan_i1 i).choose * alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1
                have hrel : (∑ i : I₁, c_v i • alg.V i.1) = 0 := by
                  ext a b
                  have h_all : ∀ B : Matrix (Fin 3) (Fin 3) K,
                      (∑ i : I₁, (c_v i * trace (alg.V i.1 * B))) = 0 := fun B => by
                    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hsu0_ne
                    have hexB := congrFun (congrArg (fun M => sx'₀ ᵥ* M) (alg.rotate.exact_formula B (vecMulVec sx₁ sf₁))) j₀
                    change (sx'₀ ᵥ* (vecMulVec sx₁ sf₁ * B)) j₀ =
                      (sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * trace (alg.W i * vecMulVec sx₁ sf₁)) • alg.U i)) j₀ at hexB
                    have hlhs0 : sx'₀ ᵥ* (vecMulVec sx₁ sf₁ * B) = 0 := by
                      rw [vecMulVec_mul_matrix_w7, vecMul_vecMulVec_w7, hs01, zero_smul]
                    rw [hlhs0, Pi.zero_apply] at hexB
                    have hsum_I1 : (sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * trace (alg.W i * vecMulVec sx₁ sf₁)) • alg.U i)) j₀ =
                        ∑ i : I₁, (c_v i * trace (alg.V i.1 * B)) * su₀ j₀ := by
                      have hlin : sx'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * trace (alg.W i * vecMulVec sx₁ sf₁)) • alg.U i) =
                          ∑ i : I, (trace (alg.V i * B) * trace (alg.W i * vecMulVec sx₁ sf₁)) • (sx'₀ ᵥ* alg.U i) := by
                        ext j; simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
                          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
                        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                      rw [hlin, Finset.sum_apply]
                      -- Split sum over `I` cleanly using `Finset.sum_filter` or `if`:
                      calc (∑ x : I, (trace (alg.V x * B) * trace (alg.W x * vecMulVec sx₁ sf₁)) * (sx'₀ ᵥ* alg.U x) j₀)
                          = ∑ x : I, if x ∈ I₁ then (trace (alg.V x * B) * trace (alg.W x * vecMulVec sx₁ sf₁)) * (sx'₀ ᵥ* alg.U x) j₀ else 0 := by
                            refine Finset.sum_congr rfl fun i _ => ?_
                            by_cases hi1 : i ∈ I₁
                            · simp [hi1]
                            · rw [if_neg hi1]
                              by_cases hiR : i ∈ R_vis
                              · have h_or : i ∈ I₀ ∨ i ∈ I_sh := by
                                  have hm : i ∈ I₀ ∪ I₁ ∪ I_sh := hR_part ▸ hiR
                                  rcases hm with (h0 | h1) | hs
                                  · exact Or.inl h0
                                  · exact False.elim (hi1 h1)
                                  · exact Or.inr hs
                                rcases h_or with hi0 | hsh
                                · rw [show trace (alg.W i * vecMulVec sx₁ sf₁) = 0 from (hI₀_pure i hi0).2, mul_zero, zero_mul]
                                · rw [hsh_empty] at hsh; exact False.elim hsh
                              · have h0 : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i = 0 := Classical.not_not.mp fun hnz => hiR ⟨_, hsξ1, hnz⟩
                                rw [show trace (alg.W i * vecMulVec sx₁ sf₁) = 0 from h0, mul_zero, zero_mul]
                        _ = ∑ i : I₁, (c_v i * trace (alg.V i.1 * B)) * su₀ j₀ := by
                            rw [← Finset.sum_filter]
                            refine (Finset.sum_bij (fun (i : I₁) _ => i.1)
                              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
                              (fun _ _ _ _ h => Subtype.ext h)
                              (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
                              fun i _ => ?_).symm
                            dsimp [c_v]
                            have hspec := (hspan_i1 i).choose_spec
                            have hj := congrFun hspec.symm j₀
                            change (sx'₀ ᵥ* alg.U i.1) j₀ = (hspan_i1 i).choose * su₀ j₀ at hj
                            rw [hj]; change _ = (trace (alg.V i.1 * B) * alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i.1) * ((hspan_i1 i).choose * su₀ j₀)
                            ring
                    rw [hsum_I1, ← Finset.sum_mul] at hexB
                    exact (mul_eq_zero.mp hexB.symm).resolve_right hj₀
                  have hM0 : (∑ i : I₁, c_v i • alg.V i.1) = 0 := by
                    ext r s
                    have h0 := h_all (vecMulVec (Pi.single s 1) (Pi.single r 1))
                    have hcalc : (∑ i : I₁, c_v i • alg.V i.1) r s = ∑ i : I₁, c_v i * trace (alg.V i.1 * vecMulVec (Pi.single s 1) (Pi.single r 1)) := by
                      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace_mul_vecMulVec_w7]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      have hm : (Pi.single r (1 : K)) ⬝ᵥ (alg.V i.1 *ᵥ Pi.single s 1) = alg.V i.1 r s := by
                        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
                      rw [hm]
                    rw [hcalc]; exact h0
                  have h0 := congrFun (congrFun hM0 a) b
                  simpa using h0
                have hci1_ne : c_v ⟨i₁, hi1_mem⟩ ≠ 0 := by
                  dsimp [c_v]
                  have hc_ne : (hspan_i1 ⟨i₁, hi1_mem⟩).choose ≠ 0 := fun h0 => hi1_u0 (by
                    have hs := (hspan_i1 ⟨i₁, hi1_mem⟩).choose_spec
                    rw [h0, zero_smul] at hs; exact hs.symm)
                  have hg_ne : alg.toCoefficients.gamma (vecMulVec sx₁ sf₁) i₁ ≠ 0 := by
                    by_contra hg0
                    exact Set.disjoint_left.mp hdisj01 ⟨hi1_mem.1, hg0⟩ hi1_mem
                  exact mul_ne_zero hc_ne hg_ne
                have hsub : Submodule.span K (alg.V '' I₁) = Submodule.span K (alg.V '' (I₁ \ {i₁})) := by
                  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono Set.diff_subset))
                  rintro _ ⟨i, hi, rfl⟩
                  by_cases heq : i = i₁
                  · rw [heq]
                    have hsum_eq : alg.V i₁ = ∑ j ∈ Finset.univ.erase ⟨i₁, hi1_mem⟩, (-( (c_v ⟨i₁, hi1_mem⟩)⁻¹ * c_v j)) • alg.V j.1 := by
                      have h1 := Finset.add_sum_erase Finset.univ (fun j : I₁ => c_v j • alg.V j.1) (Finset.mem_univ ⟨i₁, hi1_mem⟩)
                      rw [hrel] at h1
                      have hneg := eq_neg_of_add_eq_zero_left h1
                      have hsm := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => (c_v ⟨i₁, hi1_mem⟩)⁻¹ • M) hneg
                      rw [smul_smul, inv_mul_cancel₀ hci1_ne, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hsm
                      rw [hsm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [smul_smul, neg_smul]
                    rw [hsum_eq]; refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
                    exact Submodule.subset_span ⟨j.1, ⟨j.2, fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)⟩, rfl⟩
                  · exact Submodule.subset_span ⟨i, ⟨hi, heq⟩, rfl⟩
                rw [hsub]
                refine (finrank_span_le_card (R := K) _).trans (by
                  rw [← Set.ncard_eq_toFinset_card']; refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
                  rw [Set.ncard_sdiff_singleton_of_mem hi1_mem, hn1_4])
            · exact (finrank_span_le_card (R := K) _).trans (by
                rw [← Set.ncard_eq_toFinset_card']; exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [hn1_3]))
            · exact (finrank_span_le_card (R := K) _).trans (by
                rw [← Set.ncard_eq_toFinset_card']; exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [hn1_3]))
          have hdim3 : finrank K (matricesInto (S := Fin 3) (Submodule.span K {sf₁})) = 3 := by
            rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hsf₁_ne]
          have heq_span : matricesInto (S := Fin 3) (Submodule.span K {sf₁}) = Submodule.span K (alg.V '' I₁) :=
            Submodule.eq_of_le_of_finrank_eq hD1_base_le (by
              have hlo := Submodule.finrank_mono hD1_base_le; omega)
          exact fun i hi => heq_span ▸ Submodule.subset_span ⟨i, hi, rfl⟩
        exact leaf2_single_row_non241_excluded alg hl F hF G hG8 hGF sx₀ sx₁ sx'₀ sx'₁ sf₀ sf₁ sz₀ sz₁
          hsx0F hsx1F hsF_span hs00 hs01 hs10 hs11 hsf00 hsf01 hsf10 hsf11 hsξ0 hsξ1 hsT_span
          I₀ I₁ I_sh i_star hG_split hR_part hi_star_not_vis hI₀_pure hV_I₁_D1 hIsh_pure
    -- Now dispatch `u₀ = 0 ∨ u₁ = 0` to `hsing_wlog`:
    rcases not_and_or.mp hboth_u with hu0_0 | hu1_0
    · -- `u₀ = 0`, so `u₁ ≠ 0` (`H_mat ≠ 0`)! Swap `(x₀, x'₀, f₀, z₀) ↔ (x₁, x'₁, f₁, z₁)`:
      have hu0_0 : u₀ = 0 := not_not.mp hu0_0
      have hu1_ne : u₁ ≠ 0 := fun hu1 => hH_ne (by
        ext j b; fin_cases b
        · exact congrFun hu0_0 j
        · exact congrFun hu1 j)
      have hF_span1 : F = Submodule.span K ({x₁, x₀} : Set (Fin 3 → K)) := by rw [Set.pair_comm]; exact hF_span
      have hT_span1 : alg.toCoefficients.supportedTests G =
          Submodule.span K ({vecMulVec x₁ f₁, vecMulVec x₀ f₀} : Set (Matrix (Fin 3) (Fin 3) K)) := by
        rw [Set.pair_comm]; exact hT_span
      refine hsing_wlog x₁ x₀ x'₁ x'₀ f₁ f₀ z₁ z₀ u₁ hx₁F hx₀F hF_span1 h11 h10 h01 h00 hf11 hf10 hf01 hf00
        hf1z hf0z hξ₁ hξ₀ hT_span1 hu1_ne ?_ ?_ ?_ ?_
      · intro i hu0_ne
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hcol0 := (hS0'_cols i)
        have hS0_zero_0 : ∀ j, (S₀' (Pi.single i 1)) j 0 = 0 := fun j => by
          rw [hr_eq]; change r_i * u₀ j = 0; rw [hu0_0, Pi.zero_apply, mul_zero]
        have hd_0 : d i = 0 := by
          by_contra hd_nz
          apply hu0_ne; ext j; have h0 := (hS0'_cols i j).1
          change S₀' (Pi.single i 1) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j at h0
          rw [hS0_zero_0 j] at h0
          exact (mul_eq_zero.mp h0.symm).resolve_left hd_nz
        exact (hd_iff_0 i).mpr hd_0
      · intro i hg0_0
        have hdc : d i = c_reg⁻¹ := (hd_iff_c i).mp hg0_0
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hS0_zero_0 : ∀ j, (S₀' (Pi.single i 1)) j 0 = 0 := fun j => by
          rw [hr_eq]; change r_i * u₀ j = 0; rw [hu0_0, Pi.zero_apply, mul_zero]
        ext j; have h0 := (hS0'_cols i j).1
        change S₀' (Pi.single i 1) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j at h0
        rw [hS0_zero_0 j, hdc] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hc_reg)
      · intro i hg1_ne hg0_ne
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hfac : (d i - c_reg⁻¹) * c_reg⁻¹ ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (mt (hd_iff_c i).mpr hg0_ne)) (inv_ne_zero hc_reg)
        have heq : x'₁ ᵥ* alg.U i.1 = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) • u₁ := by
          ext j; have h1 := (hS0'_cols i j).2; rw [hr_eq] at h1
          have h1' : r_i * u₁ j = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j := h1
          calc (x'₁ ᵥ* alg.U i.1) j = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) := by rw [inv_mul_cancel_left₀ hfac]
            _ = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (r_i * u₁ j) := by rw [← h1']
            _ = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) * u₁ j := by ring
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · intro i hg1_0
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hfac : (d i - c_reg⁻¹) * c_reg⁻¹ ≠ 0 := by
          rw [(hd_iff_0 i).mp hg1_0, zero_sub]
          exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc_reg)) (inv_ne_zero hc_reg)
        have heq : x'₁ ᵥ* alg.U i.1 = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) • u₁ := by
          ext j; have h1 := (hS0'_cols i j).2; rw [hr_eq] at h1
          have h1' : r_i * u₁ j = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j := h1
          calc (x'₁ ᵥ* alg.U i.1) j = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) := by rw [inv_mul_cancel_left₀ hfac]
            _ = ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹ * (r_i * u₁ j) := by rw [← h1']
            _ = (r_i * ((d i - c_reg⁻¹) * c_reg⁻¹)⁻¹) * u₁ j := by ring
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · -- `u₁ = 0`, so `u₀ ≠ 0`:
      have hu1_0 : u₁ = 0 := not_not.mp hu1_0
      have hu0_ne : u₀ ≠ 0 := fun hu0 => hH_ne (by
        ext j b; fin_cases b
        · exact congrFun hu0 j
        · exact congrFun hu1_0 j)
      refine hsing_wlog x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ u₀ hx₀F hx₁F hF_span h00 h01 h10 h11 hf00 hf01 hf10 hf11
        hf0z hf1z hξ₀ hξ₁ hT_span hu0_ne ?_ ?_ ?_ ?_
      · intro i hu1_ne
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hS0_zero_1 : ∀ j, (S₀' (Pi.single i 1)) j 1 = 0 := fun j => by
          rw [hr_eq]; change r_i * u₁ j = 0; rw [hu1_0, Pi.zero_apply, mul_zero]
        have hdc : d i = c_reg⁻¹ := by
          by_contra hne_c; apply hu1_ne; ext j
          have h1 := (hS0'_cols i j).2
          change S₀' (Pi.single i 1) j 1 = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j at h1
          rw [hS0_zero_1 j] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne_c) (inv_ne_zero hc_reg))
        exact (hd_iff_c i).mpr hdc
      · intro i hg1_0
        have hd0 : d i = 0 := (hd_iff_0 i).mp hg1_0
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hS0_zero_1 : ∀ j, (S₀' (Pi.single i 1)) j 1 = 0 := fun j => by
          rw [hr_eq]; change r_i * u₁ j = 0; rw [hu1_0, Pi.zero_apply, mul_zero]
        ext j; have h1 := (hS0'_cols i j).2
        change S₀' (Pi.single i 1) j 1 = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j at h1
        rw [hS0_zero_1 j, hd0, zero_sub] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc_reg)) (inv_ne_zero hc_reg))
      · intro i hg0_ne hg1_ne
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hd0 : d i ≠ 0 := mt (hd_iff_0 i).mpr hg1_ne
        have heq : x'₀ ᵥ* alg.U i.1 = (r_i * (d i)⁻¹) • u₀ := by
          ext j; have h0 := (hS0'_cols i j).1; rw [hr_eq] at h0
          have h0' : r_i * u₀ j = d i * (x'₀ ᵥ* alg.U i.1) j := h0
          calc (x'₀ ᵥ* alg.U i.1) j = (d i)⁻¹ * (d i * (x'₀ ᵥ* alg.U i.1) j) := by field_simp [hd0]
            _ = (d i)⁻¹ * (r_i * u₀ j) := by rw [← h0']
            _ = (r_i * (d i)⁻¹) * u₀ j := by ring
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · intro i hg0_0
        obtain ⟨r_i, hr_eq⟩ := hcoeff_H i
        have hdc : d i = c_reg⁻¹ := (hd_iff_c i).mp hg0_0
        have hd0 : d i ≠ 0 := hdc ▸ inv_ne_zero hc_reg
        have heq : x'₀ ᵥ* alg.U i.1 = (r_i * (d i)⁻¹) • u₀ := by
          ext j; have h0 := (hS0'_cols i j).1; rw [hr_eq] at h0
          have h0' : r_i * u₀ j = d i * (x'₀ ᵥ* alg.U i.1) j := h0
          calc (x'₀ ᵥ* alg.U i.1) j = (d i)⁻¹ * (d i * (x'₀ ᵥ* alg.U i.1) j) := by field_simp [hd0]
            _ = (d i)⁻¹ * (r_i * u₀ j) := by rw [← h0']
            _ = (r_i * (d i)⁻¹) * u₀ j := by ring
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end Leaf2SevenVisibleExterior

end MMRank.ExactAlgorithm
