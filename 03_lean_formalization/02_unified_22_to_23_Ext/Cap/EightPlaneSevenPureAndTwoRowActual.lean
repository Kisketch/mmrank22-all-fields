import Cap.EightPlaneSharedImageAndRegularBasis
import Cap.ThreeTermTestBothSides

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

private noncomputable def seven_pure_basis
    (k X : Type*) [Field k] [AddCommGroup X] [Module k X] [Module.Finite k X] :
    Basis (Fin (finrank k X)) k X := Module.finBasis k X

section SevenPureShortActual

variable {K I : Type*} [Field K] [Fintype I] [UpstreamW64Capacities K I]

/-- Every nonzero `U`-factor condition `alg.U i ≠ 0` holds unconditionally at length `21`
    by `pair_col_elim_false_ep`. -/
lemma U_ne_zero_at_twenty_one
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (i : I) :
    alg.U i ≠ 0 := by
  intro hU0
  let μ : I → K := fun k => if k = i then 1 else 0
  exact pair_col_elim_false_ep alg hl μ i (by simp [μ]) fun A B => by
    rw [Finset.sum_eq_single i
      (fun k _ hki => by simp [μ, hki])
      (fun hm => False.elim (hm (Finset.mem_univ i)))]
    simp [μ, hU0]

/-- Every nonzero `V`-factor condition `alg.V i ≠ 0` holds unconditionally at length `21`
    by `pair_col_elim_false_ep`. -/
lemma V_ne_zero_at_twenty_one
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (i : I) :
    alg.V i ≠ 0 := by
  intro hV0
  let μ : I → K := fun k => if k = i then 1 else 0
  exact pair_col_elim_false_ep alg hl μ i (by simp [μ]) fun A B => by
    rw [Finset.sum_eq_single i
      (fun k _ hki => by simp [μ, hki])
      (fun hm => False.elim (hm (Finset.mem_univ i)))]
    simp [μ, hV0]

/-- Over any `[Field K]`, if `ξ₀ = vecMulVec x₀ f₀ ∈ supportedTests G` (`x'₀ ⬝ᵥ x₀ = 1`,
    `x'₀ ⬝ᵥ x₁ = 0`, `f₀ ⬝ᵥ z₀ = 1`) and `G = I₀ ∪ I₁ ∪ {i_star}` with `I₀.ncard = 3`,
    `∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace x₁`, and `γ(ξ₀, i_star) = 0` (without requiring
    `γ(ξ₀, i) = 0` on `I₁`), contracting `alg.rotate.exact_formula B ξ₀` with `x'₀` proves
    `∀ i ∈ I₀, alg.V i ∈ matricesInto (span {f₀})`. -/
lemma three_pure_row_labels_V_in_D0
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G I₀ I₁ : Set I) (i_star : I)
    (x₀ x₁ x'₀ f₀ z₀ : Fin 3 → K)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (hf00 : f₀ ⬝ᵥ z₀ = 1)
    (hξ₀_T : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hG_part : G = I₀ ∪ I₁ ∪ {i_star})
    (hI₀_card : I₀.ncard = 3)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁)
    (hi_star_ξ0 : alg.toCoefficients.gamma (vecMulVec x₀ f₀) i_star = 0) :
    ∀ i ∈ I₀, alg.V i ∈ matricesInto (S := Fin 3) (Submodule.span K {f₀}) := by
  classical
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  let ξ₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ f₀
  let w_vec : I₀ → (Fin 3 → K) :=
    fun i => alg.toCoefficients.gamma ξ₀ i.1 • (x'₀ ᵥ* alg.U i.1)
  have hcontract : ∀ B : Matrix (Fin 3) (Fin 3) K,
      f₀ ᵥ* B = ∑ i : I₀, trace (alg.V i.1 * B) • w_vec i := fun B => by
    have hex := congrArg (fun M => x'₀ ᵥ* M) (alg.rotate.exact_formula B ξ₀)
    have hlhs : x'₀ ᵥ* (ξ₀ * B) = f₀ ᵥ* B := by
      ext j
      have hsum : (x'₀ ᵥ* (ξ₀ * B)) j = (x'₀ ⬝ᵥ x₀) * (f₀ ᵥ* B) j := by
        simp only [ξ₀, Matrix.vecMul, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [hsum, h00, one_mul]
    rw [hlhs] at hex
    change f₀ ᵥ* B = x'₀ ᵥ* ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i at hex
    have hlin :
        x'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i) =
        ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i) := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I₀)] at hex
    have hout0 : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ I₀),
        (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot0 : i ∉ I₀ := (Finset.mem_filter.mp hi).2
        by_cases hiG : i ∈ G
        · rw [hG_part] at hiG
          rcases hiG with (hi0 | hi1) | histar
          · exact False.elim (hnot0 hi0)
          · obtain ⟨u₁, hu₁⟩ := hI₁_pure i hi1
            have hx0u : x'₀ ᵥ* alg.U i = 0 := by
              rw [← hu₁]
              ext j
              calc
                (x'₀ ᵥ* vecMulVec x₁ u₁) j = (x'₀ ⬝ᵥ x₁) * u₁ j := by
                  simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [h01, zero_mul]
            rw [hx0u, smul_zero]
          · rw [Set.mem_singleton_iff.mp histar, hi_star_ξ0, mul_zero, zero_smul]
        · rw [(Coefficients.mem_supportedTests _ _ _).mp hξ₀_T i hiG, mul_zero, zero_smul]
    rw [hout0, add_zero] at hex
    rw [hex]
    exact Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : I₀))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      (fun i _ => by dsimp [w_vec]; rw [smul_smul])
  have hspan_top : Submodule.span K (Set.range w_vec) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨B, hB⟩ := exists_vecMul_eq f₀ hf₀_ne q
    rw [← hB, hcontract B]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli_w : LinearIndependent K w_vec := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card I₀ = finrank K (Submodule.span K (Set.range w_vec))
    rw [Set.fintypeCard_eq_ncard, hI₀_card, hspan_top, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hkill : ∀ (i : I₀) (z : Fin 3 → K), f₀ ⬝ᵥ z = 0 → alg.V i.1 *ᵥ z = 0 := by
    intro i z hfz
    ext j
    have hB0 : f₀ ᵥ* vecMulVec z (Pi.single j (1 : K)) = 0 := by
      ext k
      calc
        (f₀ ᵥ* vecMulVec z (Pi.single j (1 : K))) k =
            (f₀ ⬝ᵥ z) * (Pi.single j (1 : K) : Fin 3 → K) k := by
          simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hfz, zero_mul]
    have hsum0 := (hcontract (vecMulVec z (Pi.single j (1 : K)))).symm.trans hB0
    have htr0 : trace (alg.V i.1 * vecMulVec z (Pi.single j (1 : K))) = 0 :=
      Fintype.linearIndependent_iff.mp hli_w _ hsum0 i
    rw [trace_mul_vecMulVec_ep] at htr0
    simpa [dotProduct, Pi.single_apply] using htr0
  intro i hi0
  refine ⟨fun r => ⟨((alg.V i r) ⬝ᵥ z₀) • f₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩, ?_⟩
  ext r c
  have hdot_s : ∀ w : Fin 3 → K, w ⬝ᵥ Pi.single c (1 : K) = w c := fun w => by
    simp [dotProduct, Pi.single_apply]
  let v_c : Fin 3 → K := Pi.single c (1 : K) - (f₀ c) • z₀
  have hfv : f₀ ⬝ᵥ v_c = 0 := by
    simp only [v_c, dotProduct_sub, dotProduct_smul, hdot_s, smul_eq_mul, hf00, mul_one, sub_self]
  have hVr : (alg.V i r) ⬝ᵥ v_c = 0 := congrFun (hkill ⟨i, hi0⟩ v_c hfv) r
  simp only [v_c, dotProduct_sub, dotProduct_smul, hdot_s, smul_eq_mul] at hVr
  change ((alg.V i r) ⬝ᵥ z₀) * f₀ c = alg.V i r c
  linear_combination -hVr

set_option maxHeartbeats 1600000 in
/-- **Actual `ExactAlgorithm` Proof of `eight_plane_seven_pure_short.md` (`[Infinite K]`)**:
    Given an `8`-label `2`-D column plane `G = I₀ ∪ I₁ ∪ {i_star}` with regular rank-`1` test
    basis `{ξ₀ = x₀ ⊗ f₀, ξ₁ = x₁ ⊗ f₁}`, `|I₀| = 3` pure in row `x₀`, `|I₁| = 4` pure in row `x₁`
    (`γ(ξ₀, i) = 0` on `I₁`), and `γ(ξ₀, i_star) = 0`, derives `False` directly from `alg`. -/
theorem eight_plane_seven_pure_short_actual [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G I₀ I₁ : Set I) (i_star : I)
    (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf10 : f₁ ⬝ᵥ z₀ = 0)
    (hξ₀_T : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁_T : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hT_span : alg.toCoefficients.supportedTests G =
      Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)))
    (hG_part : G = I₀ ∪ I₁ ∪ {i_star})
    (hdisj01 : Disjoint I₀ I₁) (hi_not0 : i_star ∉ I₀) (hi_not1 : i_star ∉ I₁)
    (hI₀_card : I₀.ncard = 3) (hI₁_card : I₁.ncard = 4)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁)
    (hi_star_ξ0 : alg.toCoefficients.gamma (vecMulVec x₀ f₀) i_star = 0) :
    False := by
  classical
  have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h00; exact one_ne_zero h00.symm
  have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h11; exact one_ne_zero h11.symm
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, zero_dotProduct] at hf00; exact one_ne_zero hf00.symm
  have hi_star_G : i_star ∈ G := by rw [hG_part]; simp
  have hI₀_sub_G : I₀ ⊆ G := fun i hi => by rw [hG_part]; exact Or.inl (Or.inl hi)
  have hI₁_sub_G : I₁ ⊆ G := fun i hi => by rw [hG_part]; exact Or.inl (Or.inr hi)
  -- Step 1: `h₀ := x'₀ ᵥ* alg.U i_star ≠ 0` by `column_class_capacity_at_twenty_one` (`4 + 1 > 4`):
  let h₀ : Fin 3 → K := x'₀ ᵥ* alg.U i_star
  have hh₀_ne : h₀ ≠ 0 := by
    intro hh0
    have hU_star : alg.U i_star ∈ fixedColumnSpace (Q := Fin 3) x₁ := by
      have hdec := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
        (alg.U i_star) (hGF i_star hi_star_G)
      change x'₀ ᵥ* alg.U i_star = 0 at hh0
      rw [hh0] at hdec
      have h0v : vecMulVec x₀ (0 : Fin 3 → K) = 0 := by ext a b; simp [vecMulVec]
      rw [h0v, zero_add] at hdec
      exact ⟨x'₁ ᵥ* alg.U i_star, hdec.symm⟩
    have hspan_5 : Submodule.span K (alg.U '' insert i_star I₁) ≤ fixedColumnSpace (Q := Fin 3) x₁ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rcases hi with rfl | hi1
      · exact hU_star
      · exact hI₁_pure i hi1
    have hcap4 := (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₁ hx₁_ne
      (insert i_star I₁) hspan_5).1
    rw [Set.ncard_insert_of_notMem hi_not1 (Set.toFinite I₁), hI₁_card] at hcap4
    omega
  obtain ⟨y_star, hy_star_raw⟩ := exists_dotProduct_eq_one h₀ hh₀_ne
  have hh₀_ystar : h₀ ⬝ᵥ y_star = 1 := by rw [dotProduct_comm, hy_star_raw]
  let W_ker : Submodule K (Fin 3 → K) := coordinateHyperplane h₀
  have hW_dim2 : finrank K W_ker = 2 := by
    have hh := finrank_coordinateHyperplane_add_one h₀ hh₀_ne
    change finrank K W_ker + 1 = Fintype.card (Fin 3) at hh
    rw [Fintype.card_fin] at hh; omega
  -- Step 2: `alg.V i ∈ D₀ := matricesInto (span {f₀})` for all `i ∈ I₀` via `three_term_outer_test_both_sides`:
  let D₀ : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
    matricesInto (S := Fin 3) (Submodule.span K {f₀})
  have hD₀_dim3 : finrank K D₀ = 3 := by
    rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hf₀_ne]
  have hV_I₀_D₀ : ∀ i ∈ I₀, alg.V i ∈ D₀ :=
    alg.three_pure_row_labels_V_in_D0 G I₀ I₁ i_star x₀ x₁ x'₀ f₀ z₀
      h00 h01 hf00 hξ₀_T hG_part hI₀_card hI₁_pure hi_star_ξ0
  -- Step 3: 13-term exterior spectral grouping on `J = Gᶜ`:
  have hG_eq := alg.eight_plane_eq_full_plane hl F hF G hG8 hGF
  let J : Set I := Gᶜ
  letI : Fintype J := @Subtype.fintype I (· ∈ J) (fun a => Classical.propDecidable (a ∈ J)) inferInstance
  have horthF : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  obtain ⟨x_n, hxn_mem, hxn_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal F ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horthF; omega)
  have hα_raw_ne : ∀ j : J, x_n ᵥ* alg.U j.1 ≠ 0 := fun j hz => by
    have hj_not : j.1 ∉ G := j.2
    rw [hG_eq] at hj_not
    apply hj_not
    change (alg.U j.1).transpose ∈ matricesInto (S := Fin 3) F
    rw [mem_matricesInto]
    rintro _ ⟨y, rfl⟩
    rw [← coordinateOrthogonal_involutive F]
    intro w hw
    rw [eq_span_singleton_of_mem_of_finrank_eq_one horthF hxn_mem hxn_ne] at hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change (c • x_n) ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = 0
    have h0 : x_n ⬝ᵥ ((alg.U j.1).transpose.vecMulLinear y) = (x_n ᵥ* alg.U j.1) ⬝ᵥ y := by
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.transpose_apply, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [smul_dotProduct, smul_eq_mul, h0, hz, zero_dotProduct, mul_zero]
  let evalForm : J → (Fin 3 → K) →ₗ[K] K := fun j =>
    { toFun := fun y => (x_n ᵥ* alg.U j.1) ⬝ᵥ y
      map_add' := dotProduct_add _
      map_smul' := fun r y => dotProduct_smul r _ y }
  obtain ⟨y₀, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (Fin 3 → K)) evalForm fun j => by
      obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x_n ᵥ* alg.U j.1) (hα_raw_ne j)
      exact ⟨y, Submodule.mem_top, by
        change (x_n ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩
  have hy₀_nz' : ∀ j : J, (x_n ᵥ* alg.U j.1) ⬝ᵥ y₀ ≠ 0 := hy₀_nz
  let α : I → (Fin 3 → K) := fun i =>
    if i ∈ J then (((x_n ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x_n ᵥ* alg.U i) else 0
  have hy₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := fun j hj => by
    simp only [α, hj, ↓reduceIte, smul_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ (hy₀_nz' ⟨j, hj⟩)
  have hB9 : finrank K (sevenPlaneMapBEp alg J).range = 9 := by
    have hJ_eq : J = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}ᶜ := by
      dsimp [J]; rw [hG_eq]
    rw [hJ_eq]
    exact alg.seven_plane_mapB_range_eq_nine_ep F hF
  have hJ13 : Fintype.card J = 13 := by
    rw [Set.fintypeCard_eq_ncard]
    have hs := Set.ncard_add_ncard_compl G
    rw [hG8, Nat.card_eq_fintype_card, hl] at hs
    change 8 + J.ncard = 21 at hs; omega
  let S := (sevenPlaneMapBEp alg J).ker
  have hKB4 : finrank K S = 4 := by
    have hd := (sevenPlaneMapBEp alg J).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hJ13, hB9] at hd
    change 9 + finrank K S = 13 at hd; omega
  have hT2 : finrank K (alg.toCoefficients.supportedTests G) = 2 :=
    alg.plane_supportedTests_dim_eq_two_of_card_eq_eight_ep hl F hF G hG8 hGF
  obtain ⟨hCold6, hT_le_Cold⟩ : finrank K (oldOutSubspaceEp x_n) = 6 ∧
      alg.toCoefficients.supportedTests G ≤ oldOutSubspaceEp x_n := by
    have h := alg.seven_plane_old_output_subspace_le_ep F x_n hxn_ne hxn_mem
    rwa [← hG_eq] at h
  have hxn_U : ∀ i ∈ G, x_n ᵥ* alg.U i = 0 := fun i hi => by
    ext c
    have hcol : Pi.single c (1 : K) ᵥ* (alg.U i).transpose ∈ F :=
      (mem_matricesInto F _).mp (hGF i hi) ⟨Pi.single c 1, rfl⟩
    have hd := hxn_mem _ hcol
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hd
  let qMap : oldOutSubspaceEp x_n →ₗ[K] (J → K) :=
    { toFun := fun C j => ((x_n ᵥ* alg.U j.1) ⬝ᵥ y₀) * trace (alg.W j.1 * C.1)
      map_add' := fun _ _ => by ext j; simp [trace_add, mul_add]
      map_smul' := fun _ _ => by ext j; simp [trace_smul, smul_eq_mul]; ring }
  have hQ_le_E : qMap.range ≤ (sevenPlaneExtMapEEp alg α J).ker := by
    rintro _ ⟨C, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y; ext r c
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.single c r (1 : K)
    have hBtr : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B) = M r c := fun M => by
      fin_cases r <;> fin_cases c <;>
        simp [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
    rw [← hBtr ((sevenPlaneExtMapEEp alg α J (qMap C)) y)]
    have he := congrArg (fun M => trace (M * C.1)) (alg.exact_formula (vecMulVec y x_n) B)
    have hlhs0 : trace ((B * vecMulVec y x_n) * C.1) = 0 := by
      have hm : (B * vecMulVec y x_n) * C.1 = vecMulVec (B *ᵥ y) (x_n ᵥ* C.1) := by
        ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [hm, C.2]; simp [Matrix.trace, vecMulVec]
    rw [hlhs0, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at he
    have hrest : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
        trace (((trace (alg.U i * vecMulVec y x_n) * trace (alg.V i * B)) • alg.W i) * C.1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiG : i ∈ G := not_not.mp (Finset.mem_filter.mp hi).2
        rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep, hxn_U i hiG, zero_dotProduct]
        simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), hrest, add_zero] at he
    have hsumJ : (∑ j : J, (trace (alg.U j.1 * vecMulVec y x_n) * trace (alg.V j.1 * B)) *
        trace (alg.W j.1 * C.1)) = 0 := by
      have hsub : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ J),
          (trace (alg.U i * vecMulVec y x_n) * trace (alg.V i * B)) * trace (alg.W i * C.1)) =
          ∑ j : J, (trace (alg.U j.1 * vecMulVec y x_n) * trace (alg.V j.1 * B)) *
            trace (alg.W j.1 * C.1) :=
        Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : J))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [← hsub]
      simpa [Matrix.smul_mul, trace_smul, smul_eq_mul] using he.symm
    have hEeq : trace (((sevenPlaneExtMapEEp alg α J (qMap C)) y) * B) =
        ∑ j : J, (trace (alg.U j.1 * vecMulVec y x_n) * trace (alg.V j.1 * B)) *
          trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapEEp, Fintype.linearCombination_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, Matrix.sum_mul, trace_sum]
      apply Finset.sum_congr rfl; intro j _
      change trace ((qMap C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hαj : α j.1 = (((x_n ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) • (x_n ᵥ* alg.U j.1) := if_pos j.2
      rw [hαj, smul_dotProduct, smul_eq_mul, trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep]
      calc ((x_n ᵥ* alg.U j.1) ⬝ᵥ y₀ * trace (alg.W j.1 * C.1)) *
            ((((x_n ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹ * ((x_n ᵥ* alg.U j.1) ⬝ᵥ y)) * trace (alg.V j.1 * B))
          = (((x_n ᵥ* alg.U j.1) ⬝ᵥ y₀) * ((x_n ᵥ* alg.U j.1) ⬝ᵥ y₀)⁻¹) *
              (((x_n ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1)) := by ring
        _ = ((x_n ᵥ* alg.U j.1) ⬝ᵥ y * trace (alg.V j.1 * B)) * trace (alg.W j.1 * C.1) := by
            rw [mul_inv_cancel₀ (hy₀_nz' j), one_mul]
    rw [hEeq, hsumJ]; simp
  have hker_q : qMap.ker.map (oldOutSubspaceEp x_n).subtype = alg.toCoefficients.supportedTests G := by
    ext C; constructor
    · rintro ⟨⟨C, hCold⟩, hk, rfl⟩; rw [Coefficients.mem_supportedTests]; intro j hjG
      exact (mul_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hk) ⟨j, hjG⟩)).resolve_left (hy₀_nz ⟨j, hjG⟩)
    · intro hC; refine ⟨⟨C, hT_le_Cold hC⟩, ?_, rfl⟩; ext j
      exact mul_eq_zero_of_right _ ((Coefficients.mem_supportedTests _ _ _).mp hC j.1 j.2)
  have hQ4 : finrank K qMap.range = 4 := by
    have hd := qMap.finrank_range_add_finrank_ker
    rw [← (oldOutSubspaceEp x_n).finrank_map_subtype_eq qMap.ker, hker_q, hT2, hCold6] at hd; omega
  have hker_le_B : (sevenPlaneExtMapEEp alg α J).ker ≤ S :=
    seven_plane_ext_kernel_le_B_kernel_ep alg α J y₀ hy₀
  have hq_eq_S : qMap.range = S :=
    Submodule.eq_of_le_of_finrank_eq (hQ_le_E.trans hker_le_B) (hQ4.trans hKB4.symm)
  have hE_eq_S : (sevenPlaneExtMapEEp alg α J).ker = S :=
    Submodule.eq_of_le_of_finrank_eq hker_le_B (by
      have h1 := Submodule.finrank_mono hQ_le_E
      have h2 := Submodule.finrank_mono hker_le_B
      omega)
  have hinv : ∀ y : Fin 3 → K, ∀ s ∈ S, sevenPlaneDiagOpEp (fun j : J => α j.1) y s ∈ S :=
    fun y s hs => (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker_ep alg α J s).mp (hE_eq_S.symm ▸ hs) y
  obtain ⟨G_idx, _, dirs, K_g, proj, hdirs_inj, hsupp, hproj_sum, _, _⟩ :=
    seven_plane_diag_invariance_spectral_split_ep (fun j : J => α j.1) S hinv
  let qMap_cod : oldOutSubspaceEp x_n →ₗ[K] S := qMap.codRestrict S fun C => hq_eq_S ▸ ⟨C, rfl⟩
  have hq_surj : Function.Surjective qMap_cod := fun s => by
    obtain ⟨C, hC⟩ := (hq_eq_S.symm ▸ s.2 : s.1 ∈ qMap.range); exact ⟨C, Subtype.ext hC⟩
  let bS := Module.finBasis K S
  choose C_b hC_b using fun k => hq_surj (bS k)
  let σ : S →ₗ[K] oldOutSubspaceEp x_n := bS.constr K C_b
  have hqσ : qMap_cod.comp σ = LinearMap.id := bS.ext fun k => by simp [σ, hC_b k]
  -- Normalized row-0 test map `φ_map : S →ₗ[K] coordinateHyperplane z₀`:
  let C_norm : S →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun s => (σ s).1 - (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀)
      map_add' := fun s₁ s₂ => by
        simp only [map_add, Submodule.coe_add, add_dotProduct, add_smul]
        have hlin : x'₀ ᵥ* ((σ s₁).1 + (σ s₂).1) = (x'₀ ᵥ* (σ s₁).1) + (x'₀ ᵥ* (σ s₂).1) := by
          ext k; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
        rw [hlin, add_dotProduct, add_smul]; abel
      map_smul' := fun c s => by
        have hlin : x'₀ ᵥ* (c • (σ s).1) = c • (x'₀ ᵥ* (σ s).1) := by
          ext k; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]
        simp only [map_smul, Submodule.coe_smul, hlin, smul_dotProduct, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_sub] }
  let φ_map : S →ₗ[K] coordinateHyperplane z₀ :=
    { toFun := fun s => ⟨x'₀ ᵥ* C_norm s, by
        change z₀ ⬝ᵥ (x'₀ ᵥ* ((σ s).1 - (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀))) = 0
        have hsub : x'₀ ᵥ* ((σ s).1 - (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀)) =
            (x'₀ ᵥ* (σ s).1) - ((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • f₀ := by
          ext k
          simp only [Matrix.vecMul, Matrix.sub_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
            dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          calc (∑ p : Fin 3, x'₀ p * (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * (x₀ p * f₀ k)))
              = ∑ p : Fin 3, (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * f₀ k) * (x'₀ p * x₀ p) :=
                Finset.sum_congr rfl fun p _ => by ring
            _ = (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * f₀ k) * (x'₀ ⬝ᵥ x₀) := by
                rw [← Finset.mul_sum]; rfl
            _ = ((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * f₀ k := by rw [h00, mul_one]
        rw [hsub, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm z₀ f₀, hf00,
          mul_one, dotProduct_comm z₀, sub_self]⟩
      map_add' := fun s₁ s₂ => Subtype.ext (by
        ext k
        simp only [map_add, Submodule.coe_add, Matrix.vecMul, Matrix.add_apply, dotProduct, mul_add,
          Finset.sum_add_distrib, Pi.add_apply])
      map_smul' := fun c s => Subtype.ext (by
        ext k
        simp only [map_smul, Submodule.coe_smul, Matrix.vecMul, Matrix.smul_apply, dotProduct,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring) }
  have hφ_surj : Function.Surjective φ_map := by
    intro φ_t
    have hxn_x0 : x_n ⬝ᵥ x₀ = 0 := by rw [dotProduct_comm]; exact hxn_mem x₀ hx₀F
    let C_t : oldOutSubspaceEp x_n := ⟨vecMulVec x₀ φ_t.1, by
      ext k
      simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      change (x_n ⬝ᵥ x₀) * φ_t.1 k = 0; rw [hxn_x0, zero_mul]⟩
    let s := qMap_cod C_t
    refine ⟨s, Subtype.ext ?_⟩
    have hdiff_T : C_t.1 - (σ s).1 ∈ alg.toCoefficients.supportedTests G := by
      rw [← hker_q]
      have hqm : qMap_cod (C_t - σ s) = 0 := by
        dsimp [s]
        rw [map_sub, show qMap_cod (σ (qMap_cod C_t)) = qMap_cod C_t from
          LinearMap.congr_fun hqσ (qMap_cod C_t), sub_self]
      exact ⟨C_t - σ s, LinearMap.mem_ker.mpr (congrArg Subtype.val hqm), rfl⟩
    rw [hT_span] at hdiff_T
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hdiff_T
    have hrow_σ : x'₀ ᵥ* (σ s).1 = φ_t.1 - a • f₀ := by
      have hrow_diff : x'₀ ᵥ* (C_t.1 - (σ s).1) = a • f₀ := by
        rw [← hab]
        ext k
        simp only [Matrix.vecMul, Matrix.add_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
          dotProduct, mul_add, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul]
        have h1 : (∑ p : Fin 3, x'₀ p * (a * (x₀ p * f₀ k))) = (a * f₀ k) * (x'₀ ⬝ᵥ x₀) := by
          trans (∑ p : Fin 3, (a * f₀ k) * (x'₀ p * x₀ p))
          · exact Finset.sum_congr rfl fun p _ => by ring
          · rw [← Finset.mul_sum]; rfl
        have h2 : (∑ p : Fin 3, x'₀ p * (b * (x₁ p * f₁ k))) = (b * f₁ k) * (x'₀ ⬝ᵥ x₁) := by
          trans (∑ p : Fin 3, (b * f₁ k) * (x'₀ p * x₁ p))
          · exact Finset.sum_congr rfl fun p _ => by ring
          · rw [← Finset.mul_sum]; rfl
        rw [h1, h2, h00, h01]; ring
      have hrow_Ct : x'₀ ᵥ* C_t.1 = φ_t.1 := by
        ext k
        simp only [C_t, Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        change (x'₀ ⬝ᵥ x₀) * φ_t.1 k = φ_t.1 k; rw [h00, one_mul]
      ext k
      have hk := congrFun hrow_diff k
      have hck := congrFun hrow_Ct k
      have hsub_k : (x'₀ ᵥ* (C_t.1 - (σ s).1)) k = (x'₀ ᵥ* C_t.1) k - (x'₀ ᵥ* (σ s).1) k := by
        simp [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [hsub_k, hck] at hk
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      linear_combination -hk
    change x'₀ ᵥ* ((σ s).1 - (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀)) = φ_t.1
    have hsub : x'₀ ᵥ* ((σ s).1 - (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • vecMulVec x₀ f₀)) =
        (x'₀ ᵥ* (σ s).1) - ((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) • f₀ := by
      ext k
      simp only [Matrix.vecMul, Matrix.sub_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply,
        dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      calc (∑ p : Fin 3, x'₀ p * (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * (x₀ p * f₀ k)))
          = ∑ p : Fin 3, (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * f₀ k) * (x'₀ p * x₀ p) :=
            Finset.sum_congr rfl fun p _ => by ring
        _ = (((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * f₀ k) * (x'₀ ⬝ᵥ x₀) := by
            rw [← Finset.mul_sum]; rfl
        _ = ((x'₀ ᵥ* (σ s).1) ⬝ᵥ z₀) * f₀ k := by rw [h00, mul_one]
    rw [hsub, hrow_σ]
    have hzφ : φ_t.1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact φ_t.2
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hzφ, hf00, mul_one, zero_sub, neg_smul, sub_neg_eq_add, sub_add_cancel]
  -- Define `B_g g` and prove the two row-0 slice inclusions:
  let B_g : G_idx → Submodule K (Matrix (Fin 3) (Fin 3) K) := fun g =>
    Submodule.span K (Set.range fun j : {j : J // α j.1 = dirs g} => alg.V j.1.1)
  let r : G_idx → ℕ := fun g => finrank K (B_g g)
  have hCnorm_van : ∀ (g : G_idx) (τ : K_g g) (j : J),
      α j.1 ≠ dirs g → trace (alg.W j.1 * C_norm τ.1) = 0 := by
    intro g τ j hj
    dsimp [C_norm]
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul]
    have hξ0_j : trace (alg.W j.1 * vecMulVec x₀ f₀) = 0 :=
      (Coefficients.mem_supportedTests _ _ _).mp hξ₀_T j.1 j.2
    rw [hξ0_j, smul_zero, sub_zero]
    have hq_eq : (qMap_cod (σ τ.1)).1 j = 0 := by
      rw [show qMap_cod (σ τ.1) = τ.1 from LinearMap.congr_fun hqσ τ.1]
      exact hsupp g τ j hj
    exact (mul_eq_zero.mp hq_eq).resolve_left (hy₀_nz' j)
  have hslice_row0 : ∀ (g : G_idx) (τ : K_g g) (w : Fin 3 → K),
      vecMulVec w (φ_map τ.1).1 -
        ((h₀ ⬝ᵥ w) * trace (alg.W i_star * C_norm τ.1)) • alg.V i_star ∈
      B_g g ⊔ D₀ := by
    intro g τ w
    have hident : vecMulVec w (φ_map τ.1).1 =
        (∑ j : {j : J // α j.1 = dirs g},
          (trace (alg.U j.1.1 * vecMulVec w x'₀) * trace (alg.W j.1.1 * C_norm τ.1)) • alg.V j.1.1) +
        (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I₀),
          (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) • alg.V i) +
        ((h₀ ⬝ᵥ w) * trace (alg.W i_star * C_norm τ.1)) • alg.V i_star := by
      ext r₀ c₀
      let B_e : Matrix (Fin 3) (Fin 3) K := Matrix.single c₀ r₀ (1 : K)
      have hBtr : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B_e) = M r₀ c₀ := fun M => by
        fin_cases r₀ <;> fin_cases c₀ <;>
          simp [B_e, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
      have hex := congrArg (fun M => trace (M * C_norm τ.1))
        (alg.exact_formula (vecMulVec w x'₀) B_e)
      have hlhs : trace ((B_e * vecMulVec w x'₀) * C_norm τ.1) =
          (vecMulVec w (φ_map τ.1).1) r₀ c₀ := by
        have hm : vecMulVec w x'₀ * C_norm τ.1 = vecMulVec w (x'₀ ᵥ* C_norm τ.1) := by
          ext a b; simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct,
            Finset.mul_sum, mul_assoc]
        rw [Matrix.mul_assoc B_e, hm, trace_mul_comm B_e, hBtr]
        rfl
      rw [hlhs, Coefficients.evaluate, Matrix.sum_mul, trace_sum] at hex
      rw [hex]
      have hterm_eq : ∀ i : I,
          trace (((trace (alg.U i * vecMulVec w x'₀) * trace (alg.V i * B_e)) • alg.W i) * C_norm τ.1) =
          (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) * alg.V i r₀ c₀ := by
        intro i
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul, hBtr (alg.V i)]
        ring
      simp_rw [hterm_eq]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J)]
      have hJ_part : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ J),
          (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) * alg.V i r₀ c₀) =
          (∑ j : {j : J // α j.1 = dirs g},
            (trace (alg.U j.1.1 * vecMulVec w x'₀) * trace (alg.W j.1.1 * C_norm τ.1)) • alg.V j.1.1) r₀ c₀ := by
        have hbij1 : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ J),
            (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) * alg.V i r₀ c₀) =
            ∑ j : J, (trace (alg.U j.1 * vecMulVec w x'₀) * trace (alg.W j.1 * C_norm τ.1)) * alg.V j.1 r₀ c₀ :=
          Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : J))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
        have hnot_g : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
            (trace (alg.U j.1 * vecMulVec w x'₀) * trace (alg.W j.1 * C_norm τ.1)) * alg.V j.1 r₀ c₀) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hCnorm_van g τ j (Finset.mem_filter.mp hj).2, mul_zero, zero_mul]
        have hbij2 : (∑ j ∈ Finset.univ.filter (fun j : J => α j.1 = dirs g),
            (trace (alg.U j.1 * vecMulVec w x'₀) * trace (alg.W j.1 * C_norm τ.1)) * alg.V j.1 r₀ c₀) =
            ∑ j : {j : J // α j.1 = dirs g},
              (trace (alg.U j.1.1 * vecMulVec w x'₀) * trace (alg.W j.1.1 * C_norm τ.1)) * alg.V j.1.1 r₀ c₀ :=
          Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_filter.mp hj).2⟩ : {j : J // α j.1 = dirs g}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hnot_g, add_zero, hbij2]
        simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hG_sum : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
          (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) * alg.V i r₀ c₀) =
          (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I₀),
            (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) • alg.V i) r₀ c₀ +
          (((h₀ ⬝ᵥ w) * trace (alg.W i_star * C_norm τ.1)) • alg.V i_star) r₀ c₀ := by
        have hfilter_G : Finset.univ.filter (fun i : I => ¬ i ∈ J) =
            insert i_star (Finset.univ.filter (fun i : I => i ∈ I₀) ∪
              Finset.univ.filter (fun i : I => i ∈ I₁)) := by
          ext i
          simp only [J, Set.mem_compl_iff, not_not, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_union]
          rw [hG_part]
          simp [or_comm, or_left_comm, or_assoc]
        have hni_star : i_star ∉ Finset.univ.filter (fun i : I => i ∈ I₀) ∪
            Finset.univ.filter (fun i : I => i ∈ I₁) := by
          simp [hi_not0, hi_not1]
        have hdisj_f : Disjoint (Finset.univ.filter (fun i : I => i ∈ I₀))
            (Finset.univ.filter (fun i : I => i ∈ I₁)) :=
          Finset.disjoint_filter.mpr fun i _ h0 h1 => Set.disjoint_left.mp hdisj01 h0 h1
        rw [hfilter_G, Finset.sum_insert hni_star, Finset.sum_union hdisj_f]
        have hI1_0 : (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I₁),
            (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) * alg.V i r₀ c₀) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            obtain ⟨u_1, hu_1⟩ := hI₁_pure i (Finset.mem_filter.mp hi).2
            have htr0 : trace (alg.U i * vecMulVec w x'₀) = 0 := by
              rw [← hu_1, trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep]
              have hv0 : x'₀ ᵥ* vecMulVec x₁ u_1 = 0 := by
                ext k
                simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct]
                simp_rw [← mul_assoc]
                rw [← Finset.sum_mul]
                change (x'₀ ⬝ᵥ x₁) * u_1 k = 0; rw [h01, zero_mul]
              change (x'₀ ᵥ* vecMulVec x₁ u_1) ⬝ᵥ w = 0
              rw [hv0, zero_dotProduct]
            rw [htr0, zero_mul, zero_mul]
        rw [hI1_0, add_zero, add_comm]
        congr 1
        · simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        · rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep]
          simp only [Matrix.smul_apply, smul_eq_mul]
          rfl
      rw [hJ_part, hG_sum]
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc]
    have hsub_eq : vecMulVec w (φ_map τ.1).1 -
        ((h₀ ⬝ᵥ w) * trace (alg.W i_star * C_norm τ.1)) • alg.V i_star =
        (∑ j : {j : J // α j.1 = dirs g},
          (trace (alg.U j.1.1 * vecMulVec w x'₀) * trace (alg.W j.1.1 * C_norm τ.1)) • alg.V j.1.1) +
        (∑ i ∈ Finset.univ.filter (fun i : I => i ∈ I₀),
          (trace (alg.U i * vecMulVec w x'₀) * trace (alg.W i * C_norm τ.1)) • alg.V i) := by
      rw [hident, add_sub_cancel_right]
    rw [hsub_eq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (hV_I₀_D₀ i (Finset.mem_filter.mp hi).2)))
  have hW_incl : ∀ (g : G_idx) (τ : K_g g), ∀ w ∈ W_ker,
      vecMulVec w (φ_map τ.1).1 ∈ B_g g ⊔ D₀ := by
    intro g τ w hw
    have h := hslice_row0 g τ w
    have hdot0 : h₀ ⬝ᵥ w = 0 := hw
    rwa [hdot0, zero_mul, zero_smul, sub_zero] at h
  have hfull_incl : ∀ (g : G_idx) (τ : K_g g),
      vecMulVec y_star (φ_map τ.1).1 ∈ B_g g ⊔ D₀ ⊔ Submodule.span K {alg.V i_star} := by
    intro g τ
    have h := hslice_row0 g τ y_star
    have hsplit : vecMulVec y_star (φ_map τ.1).1 =
        (vecMulVec y_star (φ_map τ.1).1 -
          ((h₀ ⬝ᵥ y_star) * trace (alg.W i_star * C_norm τ.1)) • alg.V i_star) +
        ((h₀ ⬝ᵥ y_star) * trace (alg.W i_star * C_norm τ.1)) • alg.V i_star := by abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  -- Step 4: Every `g` has `r g ≤ 3`, and any `g` with `r g = 3` satisfies `φ_map τ.1 = 0` on `K_g g`:
  let mapBg : ∀ g : G_idx, ({j : J // α j.1 = dirs g} → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K := fun g =>
    { toFun := fun x => ∑ j : {j : J // α j.1 = dirs g}, x j • alg.V j.1.1
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hBg_rng : ∀ g, (mapBg g).range = B_g g := fun g => by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact ⟨Pi.single j 1, by simp [mapBg]⟩
  have hgroup_proj_props : ∀ g : G_idx, (∃ j : J, α j.1 = dirs g) →
      r g ≤ 3 ∧
      ∃ (P_proj : Matrix (Fin 3) (Fin 3) K →ₗ[K] B_g g)
        (L_g : (Fin 3 → K) →ₗ[K] B_g g),
        (∀ b : B_g g, P_proj b.1 = b) ∧
        (∀ h ≠ g, ∀ b ∈ B_g h, P_proj b = 0) ∧
        (∀ (y f : Fin 3 → K), P_proj (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g f) ∧
        (r g = 3 → Function.Injective L_g) := by
    intro g ⟨j₀, hj₀⟩
    let B_notg : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
      Submodule.span K (Set.range fun j : {j : J // α j.1 ≠ dirs g} => alg.V j.1.1)
    have hdir : B_g g ⊓ B_notg = ⊥ := by
      rw [eq_bot_iff]; rintro M ⟨hgM, hngM⟩
      obtain ⟨x₁, hx₁⟩ := (hBg_rng g).symm ▸ hgM
      have hex2 : ∃ x₂ : J → K, (∀ j, α j.1 = dirs g → x₂ j = 0) ∧ (∑ j : J, x₂ j • alg.V j.1) = M := by
        clear hgM hx₁; induction hngM using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨j, rfl⟩ := h
          exact ⟨Pi.single j.1 1, fun i hi => by
            simp [Pi.single_apply, show i ≠ j.1 from fun he => j.2 (he ▸ hi)], by simp⟩
        | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
        | add _ _ _ _ ih₁ ih₂ =>
          obtain ⟨y₁, hy₁, hs₁⟩ := ih₁; obtain ⟨y₂, hy₂, hs₂⟩ := ih₂
          exact ⟨y₁ + y₂, fun j hj => by simp [hy₁ j hj, hy₂ j hj],
            by simp [add_smul, Finset.sum_add_distrib, hs₁, hs₂]⟩
        | smul c _ _ ih =>
          obtain ⟨y, hy, hs⟩ := ih
          exact ⟨c • y, fun j hj => by simp [hy j hj], by
            rw [← hs, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_smul]⟩
      obtain ⟨x₂, hx₂_0, hx₂_sum⟩ := hex2
      let x_tot : J → K := fun j => (if h : α j.1 = dirs g then x₁ ⟨j, h⟩ else 0) - x₂ j
      have hx_ker : x_tot ∈ S := by
        rw [LinearMap.mem_ker]
        simp only [sevenPlaneMapBEp, Fintype.linearCombination_apply, x_tot, sub_smul,
          Finset.sum_sub_distrib, hx₂_sum]
        have heq : (∑ j : J, (if h : α j.1 = dirs g then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = M := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
          have h0_not : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
              (if h : α j.1 = dirs g then x₁ ⟨j, h⟩ else 0) • alg.V j.1) = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, zero_smul]
          rw [h0_not, add_zero, ← hx₁]
          exact Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        rw [heq, sub_self]
      have h0 : ∀ j : {j : J // α j.1 = dirs g},
          x₁ j = ((proj g ⟨x_tot, hx_ker⟩).1 : J → K) j.1 := fun j => by
        have hp_sum := congrFun (congrArg Subtype.val (hproj_sum ⟨x_tot, hx_ker⟩)) j.1
        rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single g] at hp_sum
        · rw [hp_sum]; simp [x_tot, j.2, hx₂_0 j.1 j.2]
        · intro h _ hne; exact hsupp h (proj h ⟨x_tot, hx_ker⟩) j.1 (fun hh => hne (hdirs_inj (hh.symm.trans j.2)))
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hsum_V : (∑ j : J, ((proj g ⟨x_tot, hx_ker⟩).1 : J → K) j • alg.V j.1) = 0 := by
        simpa [sevenPlaneMapBEp, Fintype.linearCombination_apply] using
          LinearMap.mem_ker.mp (proj g ⟨x_tot, hx_ker⟩).1.2
      rw [Submodule.mem_bot, ← hx₁]; change (∑ j, x₁ j • alg.V j.1.1) = 0; rw [← hsum_V]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
      have hrest0 : (∑ j ∈ Finset.univ.filter (fun j : J => ¬ α j.1 = dirs g),
          ((proj g ⟨x_tot, hx_ker⟩).1 : J → K) j • alg.V j.1) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hsupp g (proj g ⟨x_tot, hx_ker⟩) j (Finset.mem_filter.mp hj).2, zero_smul]
      rw [hrest0, add_zero]
      exact (Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
        (fun j hj => by rw [← h0 ⟨j, (Finset.mem_filter.mp hj).2⟩])).symm
    have hsup_top : B_g g ⊔ B_notg = ⊤ := by
      rw [eq_top_iff]; intro M _
      have htop : (sevenPlaneMapBEp alg J).range = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
      obtain ⟨x, rfl⟩ := (htop ▸ Submodule.mem_top : M ∈ (sevenPlaneMapBEp alg J).range)
      simp only [sevenPlaneMapBEp, Fintype.linearCombination_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => α j.1 = dirs g)]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.sum_mem _ fun j hj =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)))
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun j hj =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, rfl⟩)))
    have hcpl : IsCompl (B_g g) B_notg := ⟨disjoint_iff.mpr hdir, codisjoint_iff.mpr hsup_top⟩
    let P_proj : Matrix (Fin 3) (Fin 3) K →ₗ[K] B_g g := (B_g g).projectionOnto B_notg hcpl
    have hPg_kill : ∀ w : Fin 3 → K, dirs g ⬝ᵥ w = 0 → ∀ z : Fin 3 → K, P_proj (vecMulVec w z) = 0 := fun w hw z => by
      have hmem_notg : vecMulVec w z ∈ B_notg := by
        by_contra hnot
        let bQ := Module.finBasis K (Matrix (Fin 3) (Fin 3) K ⧸ B_notg)
        have hqn0 : B_notg.mkQ (vecMulVec w z) ≠ 0 := fun hq => hnot ((Submodule.Quotient.mk_eq_zero B_notg).mp hq)
        obtain ⟨k₀, hk₀⟩ : ∃ k₀, bQ.repr (B_notg.mkQ (vecMulVec w z)) k₀ ≠ 0 := by
          by_contra! h0; exact hqn0 (bQ.repr.injective (by ext k; exact (h0 k).trans (by simp)))
        obtain ⟨B_t, hBt⟩ := trace_repr_ep ((bQ.coord k₀).comp B_notg.mkQ)
        have hB_notg0 : ∀ j : J, α j.1 ≠ dirs g → trace (alg.V j.1 * B_t) = 0 := fun j hj => by
          rw [trace_mul_comm, ← hBt]
          change bQ.coord k₀ (B_notg.mkQ ((fun x : {x : J // α x.1 ≠ dirs g} => alg.V x.1.1) ⟨j, hj⟩)) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B_notg).mpr (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩), map_zero]
        have hB_w0 : B_t * vecMulVec w x_n = 0 := by
          rw [alg.exact_formula (vecMulVec w x_n) B_t]; apply Finset.sum_eq_zero; intro i _
          by_cases hiG : i ∈ G
          · rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep, hxn_U i hiG, zero_dotProduct, zero_mul, zero_smul]
          · by_cases hig : α i = dirs g
            · have hαi : α i = (((x_n ᵥ* alg.U i) ⬝ᵥ y₀)⁻¹) • (x_n ᵥ* alg.U i) := if_pos hiG
              have hxU : x_n ᵥ* alg.U i = ((x_n ᵥ* alg.U i) ⬝ᵥ y₀) • dirs g := by
                rw [← hig, hαi, smul_smul, mul_inv_cancel₀ (hy₀_nz' ⟨i, hiG⟩), one_smul]
              rw [trace_mul_vecMulVec_ep, dotProduct_mulVec_eq_vecMul_ep, hxU, smul_dotProduct, smul_eq_mul, hw, mul_zero, zero_mul, zero_smul]
            · simp [hB_notg0 ⟨i, hiG⟩ hig]
        have hBt_w : B_t *ᵥ w = 0 := by
          obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hxn_ne; ext r₀
          have hrc := congrFun (congrFun hB_w0 r₀) c₀
          have hm : (B_t * vecMulVec w x_n) r₀ c₀ = (B_t *ᵥ w) r₀ * x_n c₀ := by
            simp [Matrix.mul_apply, vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hm] at hrc; exact (mul_eq_zero.mp hrc).resolve_right hc₀
        apply hk₀; change ((bQ.coord k₀).comp B_notg.mkQ) (vecMulVec w z) = 0
        rw [hBt, trace_mul_vecMulVec_ep, hBt_w, dotProduct_zero]
      exact (B_g g).projectionOnto_apply_right hcpl ⟨vecMulVec w z, hmem_notg⟩
    let L_g : (Fin 3 → K) →ₗ[K] B_g g :=
      { toFun := fun z => P_proj (vecMulVec y₀ z)
        map_add' := fun z₁ z₂ => by
          rw [show vecMulVec y₀ (z₁ + z₂) = vecMulVec y₀ z₁ + vecMulVec y₀ z₂ from by
            ext a b; simp [vecMulVec, mul_add], map_add]
        map_smul' := fun c z => by
          rw [show vecMulVec y₀ (c • z) = c • vecMulVec y₀ z from by
            ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm], map_smul]; rfl }
    have hP_outer : ∀ (y f : Fin 3 → K), P_proj (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g f := by
      intro y f
      let w := y - (dirs g ⬝ᵥ y) • y₀
      have hw_dot : dirs g ⬝ᵥ w = 0 := by
        have hg1 : dirs g ⬝ᵥ y₀ = 1 := by rw [← hj₀]; exact hy₀ j₀.1 j₀.2
        simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hg1]
      have hsplit : vecMulVec y f = vecMulVec w f + (dirs g ⬝ᵥ y) • vecMulVec y₀ f := by
        ext p q; simp [w, vecMulVec, sub_mul, add_mul]; ring
      rw [hsplit, map_add, map_smul, hPg_kill w hw_dot, zero_add]
      rfl
    have hL_surj : Function.Surjective L_g := by
      intro b
      have hb_dec : b.1 = ∑ p : Fin 3, ∑ q : Fin 3, b.1 p q • vecMulVec (Pi.single p 1) (Pi.single q 1) := by
        ext p q; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Pi.single_apply]
      refine ⟨∑ p : Fin 3, ∑ q : Fin 3, (b.1 p q * (dirs g ⬝ᵥ Pi.single p 1)) • Pi.single q 1, ?_⟩
      have hPb : P_proj b.1 = b := (B_g g).projectionOnto_apply_left hcpl b
      calc L_g (∑ p : Fin 3, ∑ q : Fin 3, (b.1 p q * (dirs g ⬝ᵥ Pi.single p 1)) • Pi.single q 1)
          = ∑ p : Fin 3, ∑ q : Fin 3, b.1 p q • ((dirs g ⬝ᵥ Pi.single p 1) • L_g (Pi.single q 1)) := by
            simp [map_sum, map_smul, smul_smul]
        _ = P_proj (∑ p : Fin 3, ∑ q : Fin 3, b.1 p q • vecMulVec (Pi.single p 1) (Pi.single q 1)) := by
            simp [map_sum, map_smul, hP_outer]
        _ = P_proj b.1 := by rw [← hb_dec]
        _ = b := hPb
    have hrg_le3 : r g ≤ 3 := by
      have h3 := LinearMap.finrank_le_finrank_of_surjective hL_surj
      simpa [r, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h3
    refine ⟨hrg_le3, P_proj, L_g,
      fun b => (B_g g).projectionOnto_apply_left hcpl b,
      fun h hne b hb => ?_, hP_outer, fun hrg3 => ?_⟩
    · have hb_not : b ∈ B_notg := by
        have hle : B_g h ≤ B_notg := by
          dsimp [B_g]; rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨⟨j.1, fun heq => hne (hdirs_inj (j.2.symm.trans heq))⟩, rfl⟩
        exact hle hb
      exact (B_g g).projectionOnto_apply_right hcpl ⟨b, hb_not⟩
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact hrg3.symm)).mpr hL_surj
  have hr_le3_all : ∀ g : G_idx, r g ≤ 3 := fun g => by
    by_cases hinh : ∃ j : J, α j.1 = dirs g
    · exact (hgroup_proj_props g hinh).1
    · have hbot : B_g g = ⊥ := by
        dsimp [B_g]; rw [Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact False.elim (hinh ⟨j.1, j.2⟩)
      dsimp [r]; rw [hbot, finrank_bot]; omega
  -- Exclude `r g = 3` from having any nonzero `φ_map τ.1`:
  have hr3_phi0 : ∀ (g : G_idx), r g = 3 → ∀ τ : K_g g, φ_map τ.1 = 0 := by
    intro g hrg3 τ
    have hinh : ∃ j : J, α j.1 = dirs g := by
      by_contra hno
      have hbot : B_g g = ⊥ := by
        dsimp [B_g]; rw [Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact False.elim (hno ⟨j.1, j.2⟩)
      dsimp [r] at hrg3; rw [hbot, finrank_bot] at hrg3; omega
    obtain ⟨_, P_proj, L_g, hP_self, hP_orth, hP_outer, hL_inj_fn⟩ := hgroup_proj_props g hinh
    have hL_inj := hL_inj_fn hrg3
    by_cases hW_act : ∃ w₀ ∈ W_ker, dirs g ⬝ᵥ w₀ ≠ 0
    · obtain ⟨w₀, hw₀W, hdw₀⟩ := hW_act
      have hother0 : ∀ (h : G_idx), h ≠ g → ∀ τ_h : K_g h, φ_map τ_h.1 = 0 := by
        intro h hne τ_h
        have hmem := hW_incl h τ_h w₀ hw₀W
        rw [Submodule.mem_sup] at hmem
        obtain ⟨b_h, hbh, d_0, hd0, hsum_bd⟩ := hmem
        have hP_app := congrArg P_proj hsum_bd.symm
        rw [map_add, hP_orth h hne b_h hbh, zero_add, hP_outer] at hP_app
        have hPd0 : P_proj d_0 ∈ Submodule.span K {L_g f₀} := by
          rcases hd0 with ⟨rows, rfl⟩
          have hdec : rowsInclusion (Submodule.span K {f₀}) rows =
              vecMulVec (fun p => (Submodule.mem_span_singleton.mp (rows p).2).choose) f₀ := by
            ext p q
            have hp := (Submodule.mem_span_singleton.mp (rows p).2).choose_spec
            change (rows p).1 q = _
            simpa [vecMulVec, Pi.smul_apply, smul_eq_mul] using (congrFun hp q).symm
          rw [hdec, hP_outer]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        rw [← hP_app] at hPd0
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPd0
        have hLin : L_g ((dirs g ⬝ᵥ w₀) • (φ_map τ_h.1).1) = L_g (c • f₀) := by
          rw [map_smul, map_smul]; exact hc.symm
        have hvec_eq := hL_inj hLin
        have hdot_z0 := congrArg (fun v => v ⬝ᵥ z₀) hvec_eq
        have hzφ : (φ_map τ_h.1).1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact (φ_map τ_h.1).2
        rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hzφ, hf00, mul_zero, mul_one] at hdot_z0
        rw [← hdot_z0, zero_smul] at hvec_eq
        exact Subtype.ext ((smul_eq_zero.mp hvec_eq).resolve_left hdw₀)
      -- Then `K_g g` alone maps onto 2-D `coordinateHyperplane z₀`, giving `4 ≤ r g = 3`!
      have hdim_ann2 : finrank K (coordinateHyperplane z₀) = 2 := by
        have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf00; exact one_ne_zero hf00.symm
        have hh := finrank_coordinateHyperplane_add_one z₀ hz₀_ne
        change finrank K (coordinateHyperplane z₀) + 1 = Fintype.card (Fin 3) at hh
        rw [Fintype.card_fin] at hh; omega
      let bAnn := Module.finBasisOfFinrankEq K (coordinateHyperplane z₀) hdim_ann2
      obtain ⟨s₀, hs₀⟩ := hφ_surj (bAnn 0)
      obtain ⟨s₁, hs₁⟩ := hφ_surj (bAnn 1)
      have hφ_g_only : ∀ s : S, φ_map s = φ_map (proj g s).1 := fun s => by
        conv_lhs => rw [← hproj_sum s]
        rw [map_sum, Finset.sum_eq_single g
          (fun h _ hne => hother0 h hne (proj h s))
          (fun hm => False.elim (hm (Finset.mem_univ g)))]
      let τ₀ := proj g s₀
      let τ₁ := proj g s₁
      have hφ0_eq : (φ_map τ₀.1).1 = (bAnn 0).1 := congrArg Subtype.val ((hφ_g_only s₀).symm.trans hs₀)
      have hφ1_eq : (φ_map τ₁.1).1 = (bAnn 1).1 := congrArg Subtype.val ((hφ_g_only s₁).symm.trans hs₁)
      let emb4 : (W_ker × W_ker) →ₗ[K] (Matrix (Fin 3) (Fin 3) K ⧸ D₀) :=
        { toFun := fun ww => D₀.mkQ (vecMulVec ww.1.1 (bAnn 0).1 + vecMulVec ww.2.1 (bAnn 1).1)
          map_add' := fun a b => by
            rw [← map_add]; congr 1; ext p q; simp [vecMulVec, add_mul]; ring
          map_smul' := fun c a => by
            rw [← map_smul]; congr 1; ext p q; simp [vecMulVec, smul_eq_mul, mul_add, mul_assoc] }
      have hemb4_inj : Function.Injective emb4 := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro ⟨w₁, w₂⟩ hk
        rw [LinearMap.mem_ker] at hk
        change D₀.mkQ (vecMulVec w₁.1 (bAnn 0).1 + vecMulVec w₂.1 (bAnn 1).1) = 0 at hk
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hk
        have hli3 : LinearIndependent K ![f₀, (bAnn 0).1, (bAnn 1).1] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hc' : c 0 • f₀ + c 1 • (bAnn 0).1 + c 2 • (bAnn 1).1 = 0 := by
            simpa [Fin.sum_univ_three, add_assoc] using hc
          have hz0_dot := congrArg (fun v => v ⬝ᵥ z₀) hc'
          have hz_b0 : (bAnn 0).1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact (bAnn 0).2
          have hz_b1 : (bAnn 1).1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact (bAnn 1).2
          rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, hf00, hz_b0, hz_b1, mul_one, mul_zero, mul_zero,
            add_zero, add_zero, zero_dotProduct] at hz0_dot
          rw [hz0_dot, zero_smul, zero_add] at hc'
          have hsub0 : c 1 • bAnn 0 + c 2 • bAnn 1 = 0 := Subtype.ext hc'
          have h01 := Fintype.linearIndependent_iff.mp bAnn.linearIndependent ![c 1, c 2]
            (by simpa [Fin.sum_univ_two] using hsub0)
          intro i; fin_cases i
          · exact hz0_dot
          · exact h01 0
          · exact h01 1
        have hw0 : w₁.1 = 0 ∧ w₂.1 = 0 := by
          rcases hk with ⟨rows, hrows⟩
          constructor <;> ext p
          · have hrow_p : vecMulVec w₁.1 (bAnn 0).1 p + vecMulVec w₂.1 (bAnn 1).1 p = (rows p).1 := by
              ext q; exact (congrFun (congrFun hrows p) q).symm
            obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp (rows p).2
            have hrel : (-c0) • f₀ + w₁.1 p • (bAnn 0).1 + w₂.1 p • (bAnn 1).1 = 0 := by
              ext q
              have hq := congrFun hrow_p q
              have hcq := congrFun hc0 q
              simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, vecMulVec, Matrix.of_apply,
                smul_eq_mul, neg_mul] at hq hcq ⊢
              linear_combination hq - hcq
            exact Fintype.linearIndependent_iff.mp hli3 ![-c0, w₁.1 p, w₂.1 p]
              (by simpa [Fin.sum_univ_three, add_assoc] using hrel) 1
          · have hrow_p : vecMulVec w₁.1 (bAnn 0).1 p + vecMulVec w₂.1 (bAnn 1).1 p = (rows p).1 := by
              ext q; exact (congrFun (congrFun hrows p) q).symm
            obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp (rows p).2
            have hrel : (-c0) • f₀ + w₁.1 p • (bAnn 0).1 + w₂.1 p • (bAnn 1).1 = 0 := by
              ext q
              have hq := congrFun hrow_p q
              have hcq := congrFun hc0 q
              simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, vecMulVec, Matrix.of_apply,
                smul_eq_mul, neg_mul] at hq hcq ⊢
              linear_combination hq - hcq
            exact Fintype.linearIndependent_iff.mp hli3 ![-c0, w₁.1 p, w₂.1 p]
              (by simpa [Fin.sum_univ_three, add_assoc] using hrel) 2
        exact Prod.ext (Subtype.ext hw0.1) (Subtype.ext hw0.2)
      have hemb4_le : emb4.range ≤ (B_g g).map D₀.mkQ := by
        rintro _ ⟨⟨w₁, w₂⟩, rfl⟩
        have hm1 : vecMulVec w₁.1 (bAnn 0).1 ∈ B_g g ⊔ D₀ := by
          rw [← hφ0_eq]; exact hW_incl g τ₀ w₁.1 w₁.2
        have hm2 : vecMulVec w₂.1 (bAnn 1).1 ∈ B_g g ⊔ D₀ := by
          rw [← hφ1_eq]; exact hW_incl g τ₁ w₂.1 w₂.2
        have hsum_m := Submodule.add_mem _ hm1 hm2
        rw [Submodule.mem_sup] at hsum_m
        obtain ⟨b', hb', d', hd', hbd⟩ := hsum_m
        refine ⟨b', hb', ?_⟩
        change D₀.mkQ b' = D₀.mkQ (vecMulVec w₁.1 (bAnn 0).1 + vecMulVec w₂.1 (bAnn 1).1)
        rw [← hbd, map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero D₀).mpr hd', add_zero]
      have h4 := LinearMap.finrank_range_of_inj hemb4_inj
      rw [Module.finrank_prod, hW_dim2] at h4
      have hle := (Submodule.finrank_mono hemb4_le).trans (Submodule.finrank_map_le D₀.mkQ (B_g g))
      change finrank K emb4.range ≤ r g at hle
      omega
    · have hW_act' : ∀ w₀ ∈ W_ker, dirs g ⬝ᵥ w₀ = 0 := fun w₀ hw₀ =>
        Classical.not_not.mp fun hne => hW_act ⟨w₀, hw₀, hne⟩
      by_contra hφ_ne
      have hφv_ne : (φ_map τ.1).1 ≠ 0 := fun hz => hφ_ne (Subtype.ext hz)
      let Q_comp : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
        LinearMap.id - (B_g g).subtype.comp P_proj
      have hQ_fix : ∀ (w : W_ker) (f : Fin 3 → K), Q_comp (vecMulVec w.1 f) = vecMulVec w.1 f := by
        intro w f
        change vecMulVec w.1 f - (P_proj (vecMulVec w.1 f)).1 = vecMulVec w.1 f
        rw [hP_outer, hW_act' w.1 w.2, zero_smul, Submodule.coe_zero, sub_zero]
      let embD : (W_ker × W_ker) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
        { toFun := fun ww => vecMulVec ww.1.1 f₀ + vecMulVec ww.2.1 (φ_map τ.1).1
          map_add' := fun a b => by ext p q; simp [vecMulVec, add_mul]; ring
          map_smul' := fun c a => by ext p q; simp [vecMulVec, smul_eq_mul, mul_add, mul_assoc] }
      have hembD_inj : Function.Injective embD := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro ⟨w₁, w₂⟩ hk
        rw [LinearMap.mem_ker] at hk
        have hw1_0 : w₁.1 = 0 := by
          ext p
          have hdot := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M p ⬝ᵥ z₀) hk
          have hzφ : (φ_map τ.1).1 ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact (φ_map τ.1).2
          have hrow : (embD (w₁, w₂)) p = w₁.1 p • f₀ + w₂.1 p • (φ_map τ.1).1 := by
            ext q; simp [embD, vecMulVec]
          rw [hrow, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            hf00, hzφ, mul_one, mul_zero, add_zero] at hdot
          have h0p : (0 : Matrix (Fin 3) (Fin 3) K) p = 0 := rfl
          rw [h0p, zero_dotProduct] at hdot
          exact hdot
        have hw2_0 : w₂.1 = 0 := by
          obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hφv_ne
          ext p
          have hpq := congrFun (congrFun hk p) q₀
          simp only [embD, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, vecMulVec,
            Matrix.of_apply, hw1_0, Pi.zero_apply, zero_mul, zero_add, Matrix.zero_apply] at hpq
          exact (mul_eq_zero.mp hpq).resolve_right hq₀
        exact Prod.ext (Subtype.ext hw1_0) (Subtype.ext hw2_0)
      have hembD_le : embD.range ≤ D₀.map Q_comp := by
        rintro _ ⟨⟨w₁, w₂⟩, rfl⟩
        have hm1 : vecMulVec w₁.1 f₀ ∈ D₀.map Q_comp :=
          ⟨vecMulVec w₁.1 f₀, ⟨fun p => ⟨w₁.1 p • f₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩,
            by
              ext p q
              change ((fun p => (⟨w₁.1 p • f₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩ :
                Submodule.span K {f₀})) p).1 q = _
              simp [vecMulVec]⟩, hQ_fix w₁ f₀⟩
        have hm2 : vecMulVec w₂.1 (φ_map τ.1).1 ∈ D₀.map Q_comp := by
          have hinc := hW_incl g τ w₂.1 w₂.2
          rw [Submodule.mem_sup] at hinc
          obtain ⟨b', hb', d', hd', hbd⟩ := hinc
          refine ⟨d', hd', ?_⟩
          rw [← hQ_fix w₂ (φ_map τ.1).1, ← hbd, map_add]
          have hQb0 : Q_comp b' = 0 := by
            change b' - (P_proj (⟨b', hb'⟩ : B_g g).1).1 = 0
            rw [hP_self ⟨b', hb'⟩, sub_self]
          rw [hQb0, zero_add]
        exact Submodule.add_mem _ hm1 hm2
      have h4 := LinearMap.finrank_range_of_inj hembD_inj
      rw [Module.finrank_prod, hW_dim2] at h4
      have hle := (Submodule.finrank_mono hembD_le).trans (Submodule.finrank_map_le Q_comp D₀)
      omega
  -- Step 5: Extract two `(g_k, τ_k)` with `r g_k ≤ 2` whose `φ_map` images span `coordinateHyperplane z₀`:
  let G_le2 := {g : G_idx // r g ≤ 2}
  letI : Fintype G_le2 :=
    @Subtype.fintype G_idx (fun g => r g ≤ 2) (fun g => Classical.propDecidable (r g ≤ 2)) inferInstance
  let bKg : ∀ g : G_le2, Basis (Fin (finrank K (K_g g.1))) K (K_g g.1) :=
    fun g => seven_pure_basis K (K_g g.1)
  let idx_tau := Σ g : G_le2, Fin (finrank K (K_g g.1))
  letI : Fintype idx_tau := Sigma.instFintype
  let tau_of : idx_tau → S := fun gt => (bKg gt.1 gt.2).1
  have hspan_ann :
      Submodule.span K (Set.range fun gt : idx_tau => φ_map (tau_of gt)) = ⊤ := by
    rw [eq_top_iff]
    intro φ_t _
    obtain ⟨s, rfl⟩ := hφ_surj φ_t
    have hs_eq : φ_map s = ∑ g : G_idx, φ_map (proj g s).1 := by
      conv_lhs => rw [← hproj_sum s]
      rw [map_sum]
    rw [hs_eq]
    refine Submodule.sum_mem _ fun g _ => ?_
    by_cases hrg2 : r g ≤ 2
    · let g' : G_le2 := ⟨g, hrg2⟩
      have hrepr := ((bKg g').sum_repr (proj g s)).symm
      have hcoe : (proj g s : S) =
          ∑ k : Fin (finrank K (K_g g'.1)), ((bKg g').repr (proj g s) k) • (bKg g' k).1 := by
        have hc := congrArg (Submodule.subtype (K_g g'.1)) hrepr
        rw [map_sum] at hc
        simpa only [map_smul, Submodule.coe_subtype] using hc
      rw [hcoe, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g', k⟩, rfl⟩)
    · have hrg3 : r g = 3 := by have := hr_le3_all g; omega
      rw [hr3_phi0 g hrg3 (proj g s)]
      exact Submodule.zero_mem _
  have hdim_ann2 : finrank K (coordinateHyperplane z₀) = 2 := by
    have hz₀_ne : z₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hf00; exact one_ne_zero hf00.symm
    have hh := finrank_coordinateHyperplane_add_one z₀ hz₀_ne
    change finrank K (coordinateHyperplane z₀) + 1 = Fintype.card (Fin 3) at hh
    rw [Fintype.card_fin] at hh; omega
  have hspan_coe :
      Submodule.span K (Set.range fun gt : idx_tau => (φ_map (tau_of gt)).1) = coordinateHyperplane z₀ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨gt, rfl⟩; exact (φ_map (tau_of gt)).2
    · intro v hv
      have hlift : ∀ w_ann : coordinateHyperplane z₀,
          w_ann ∈ Submodule.span K (Set.range fun gt : idx_tau => φ_map (tau_of gt)) →
          w_ann.1 ∈ Submodule.span K (Set.range fun gt : idx_tau => (φ_map (tau_of gt)).1) := by
        intro w_ann hmem
        induction hmem using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨gt, hgt⟩
          rw [← congrArg Subtype.val hgt]
          exact Submodule.subset_span ⟨gt, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
        | smul c x _ ihx => exact Submodule.smul_mem _ c ihx
      exact hlift ⟨v, hv⟩ (by rw [hspan_ann]; exact Submodule.mem_top)
  obtain ⟨S_two, hS_card2, hS_li⟩ :=
    pick_span_basis_subset_ep (fun gt : idx_tau => (φ_map (tau_of gt)).1) 2
      (by rw [hspan_coe, hdim_ann2])
  let eFin2 : Fin 2 ≃ S_two := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card2])).symm
  let gt_pick : Fin 2 → idx_tau := fun k => (eFin2 k).1
  let φ_pick : Fin 2 → Fin 3 → K := fun k => (φ_map (tau_of (gt_pick k))).1
  have hφ_li : LinearIndependent K φ_pick :=
    hS_li.comp eFin2 eFin2.injective
  let B_sub : Fin 2 → Submodule K (Matrix (Fin 3) (Fin 3) K) :=
    fun k => B_g (gt_pick k).1.1
  exact eight_plane_seven_pure_row_contradiction_ep z₀ f₀ hf00 h₀ y_star hh₀_ne hh₀_ystar
    (alg.V i_star) φ_pick hφ_li
    (fun k => (φ_map (tau_of (gt_pick k))).2)
    B_sub
    (fun k => (gt_pick k).1.2)
    (fun k w hw => hW_incl (gt_pick k).1.1 (bKg (gt_pick k).1 (gt_pick k).2) w hw)
    (fun k => hfull_incl (gt_pick k).1.1 (bKg (gt_pick k).1 (gt_pick k).2))

/-- **Unconditional Closure of `(p = 7, S₀ = 0)` — covering `(p = 7, δ = 1)` and `(p = 7, δ = 0, S₀ = 0)`**:
    Whenever an `8`-label column plane `G` with `(alg.visibleTestLabels G).ncard = 7` and
    `finrank K (supportedTestImage G) = 2` has `S₀ = 0` in the regular spectral defect chart
    (which holds automatically when `1 ≤ δ`, since `finrank S₀.range + 6 + δ ≤ 7`),
    `alg` reaches a direct contradiction via `eight_plane_seven_pure_short_actual`. -/
theorem eight_plane_p7_S0_zero_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv7 : (alg.visibleTestLabels G).ncard = 7)
    (hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2)
    (hS0_or_delta :
      ∀ (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K) (c_reg : K),
        x₀ ∈ F → x₁ ∈ F →
        F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) →
        x'₀ ⬝ᵥ x₀ = 1 → x'₀ ⬝ᵥ x₁ = 0 → x'₁ ⬝ᵥ x₀ = 0 → x'₁ ⬝ᵥ x₁ = 1 →
        f₀ ⬝ᵥ z₀ = 1 → f₀ ⬝ᵥ z₁ = 0 → f₁ ⬝ᵥ z₀ = 0 → f₁ ⬝ᵥ z₁ = 1 →
        z_star ≠ 0 → f₀ ⬝ᵥ z_star = 0 → f₁ ⬝ᵥ z_star = 0 →
        vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G →
        vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G →
        alg.toCoefficients.supportedTests G =
          Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) →
        c_reg ≠ 0 →
        (∀ i : alg.visibleTestLabels G,
          alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0) →
        ∀ (S₀ : (alg.visibleTestLabels G → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K),
          finrank K S₀.range + 6 +
            finrank K (Submodule.span K (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star)) ≤ 7 →
          (∀ (i : alg.visibleTestLabels G) (j : Fin 3),
            let d_i := alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
              alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
            (S₀ (Pi.single i 1)) j 0 = d_i * (x'₀ ᵥ* alg.U i.1) j ∧
            (S₀ (Pi.single i 1)) j 1 = ((d_i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) →
          finrank K S₀.range = 0) :
    False := by
  obtain ⟨x₀, x₁, x'₀, x'₁, f₀, f₁, z₀, z₁, z_star, hx₀F, hx₁F, hli_x, hF_eq,
    hx00, hx01, hx10, hx11, hli_f, _, hf00, hf01, hf10, hf11, hz_ne, hf0z, hf1z, _,
    hξ₀_T, hξ₁_T, hT_span⟩ :=
    alg.eight_plane_regular_rank_one_basis_of_row_dim_two hl F hF G hG8 hGF hrow2
  let R_vis : Set I := alg.visibleTestLabels G
  have hR_sub : R_vis ⊆ G := alg.visibleTestLabels_subset G
  have hvan_out : ∀ i ∈ G, i ∉ R_vis →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0 := fun i _ hiR =>
    ⟨by by_contra h0; exact hiR ⟨_, hξ₀_T, h0⟩,
     by by_contra h1; exact hiR ⟨_, hξ₁_T, h1⟩⟩
  have hnot_both0 : ∀ i : R_vis,
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 ≠ 0 ∨
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 ≠ 0 := by
    intro i
    by_contra! hboth
    rcases i.2 with ⟨C, hC, hγ_nz⟩
    rw [hT_span] at hC
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hC
    apply hγ_nz
    rw [← hab, map_add, map_smul, map_smul]
    simp [hboth.1, hboth.2]
  obtain ⟨c_reg, hc_reg, hc_nz⟩ := exists_regular_pencil_scalar
    (fun i : R_vis => alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1)
    (fun i : R_vis => alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1) hnot_both0
  have hc : ∀ i : R_vis,
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0 := by
    intro i
    simpa [map_add, map_smul] using hc_nz i
  obtain ⟨A, B, S₀, _, _, _, _, _, hbound, hS0_cols⟩ :=
    alg.regular_basis_second_leg_spectral_defect F G R_vis hR_sub
      (fun i hi => hGF i (hR_sub hi))
      x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star hF_eq.le
      hx00 hx01 hx10 hx11 hf00 hf01 hf10 hf11 hf0z hf1z
      hξ₀_T hξ₁_T hvan_out c_reg hc_reg hc
  rw [hv7] at hbound
  have hS0_rk0 : finrank K S₀.range = 0 :=
    hS0_or_delta x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star c_reg hx₀F hx₁F hF_eq
      hx00 hx01 hx10 hx11 hf00 hf01 hf10 hf11 hz_ne hf0z hf1z hξ₀_T hξ₁_T hT_span hc_reg hc
      S₀ hbound hS0_cols
  have hS0_zero : ∀ w, S₀ w = 0 := fun w =>
    (Submodule.mem_bot K).mp (Submodule.finrank_eq_zero.mp hS0_rk0 ▸ ⟨w, rfl⟩)
  -- Partition `R_vis = I₀ ⊔ I₁`:
  let I₀ : Set I := {i ∈ R_vis | alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0}
  let I₁ : Set I := {i ∈ R_vis | alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0}
  have hno_mixed : ∀ i : R_vis,
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0 ∨
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 = 0 := by
    intro i
    by_contra! hboth_nz
    let d_i := alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
    have hd_ne0 : d_i ≠ 0 := div_ne_zero hboth_nz.1 (hc i)
    have hd_nec : d_i - c_reg⁻¹ ≠ 0 := by
      intro heq
      have h1 : d_i = c_reg⁻¹ := sub_eq_zero.mp heq
      have h2 : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 * c_reg =
          alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 +
          c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 := by
        have h3 : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 =
            c_reg⁻¹ * alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 :=
          (div_eq_iff (hc i)).mp h1
        have h4 : c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 =
            c_reg * (c_reg⁻¹ * alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1) :=
          congrArg (fun t => c_reg * t) h3
        rw [← mul_assoc, mul_inv_cancel₀ hc_reg, one_mul] at h4
        have h5 : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 =
            alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 +
            c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 := by
          simp [Coefficients.gamma, map_add, map_smul, smul_eq_mul]
        rw [h5] at h4
        linear_combination h4
      apply hboth_nz.2
      linear_combination -h2
    have hu0_0 : x'₀ ᵥ* alg.U i.1 = 0 := by
      ext j
      have hcol0 := (hS0_cols i j).1
      rw [hS0_zero] at hcol0
      simp only [Matrix.zero_apply] at hcol0 ⊢
      exact (mul_eq_zero.mp hcol0.symm).resolve_left hd_ne0
    have hu1_0 : x'₁ ᵥ* alg.U i.1 = 0 := by
      ext j
      have hcol1 := (hS0_cols i j).2
      rw [hS0_zero] at hcol1
      simp only [Matrix.zero_apply] at hcol1 ⊢
      exact (mul_eq_zero.mp hcol1.symm).resolve_left (mul_ne_zero hd_nec (inv_ne_zero hc_reg))
    have hUi := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_eq.le hx00 hx01 hx10 hx11
      (alg.U i.1) (hGF i.1 (hR_sub i.2))
    rw [hu0_0, hu1_0] at hUi
    have hU0 : alg.U i.1 = 0 := by
      rw [hUi]; ext a b; simp [vecMulVec]
    exact U_ne_zero_at_twenty_one alg hl i.1 hU0
  have hR_uni : R_vis = I₀ ∪ I₁ := by
    ext i; constructor
    · intro hi
      rcases hno_mixed ⟨i, hi⟩ with h10 | h00_g
      · exact Or.inl ⟨hi, h10⟩
      · exact Or.inr ⟨hi, h00_g⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj01 : Disjoint I₀ I₁ :=
    Set.disjoint_left.mpr fun i ⟨hiR, h10⟩ ⟨_, h00_g⟩ => by
      rcases hnot_both0 ⟨i, hiR⟩ with h0 | h1
      · exact h0 h00_g
      · exact h1 h10
  have hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ := by
    rintro i ⟨hiR, h10⟩
    have hu1_0 : x'₁ ᵥ* alg.U i = 0 := by
      ext j
      have hcol1 := (hS0_cols ⟨i, hiR⟩ j).2
      rw [hS0_zero] at hcol1
      simp only [Matrix.zero_apply] at hcol1 ⊢
      have hd0 : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i /
          alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i = 0 := by
        rw [h10, zero_div]
      rw [hd0, zero_sub, neg_mul] at hcol1
      exact (mul_eq_zero.mp hcol1.symm).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc_reg) (inv_ne_zero hc_reg)))
    have hUi := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_eq.le hx00 hx01 hx10 hx11
      (alg.U i) (hGF i (hR_sub hiR))
    rw [hu1_0] at hUi
    refine ⟨x'₀ ᵥ* alg.U i, ?_⟩
    conv_rhs => rw [hUi]
    ext a b; simp [vecMulVec]
  have hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ := by
    rintro i ⟨hiR, h00_g⟩
    have hu0_0 : x'₀ ᵥ* alg.U i = 0 := by
      ext j
      have hcol0 := (hS0_cols ⟨i, hiR⟩ j).1
      rw [hS0_zero] at hcol0
      simp only [Matrix.zero_apply] at hcol0 ⊢
      have hdc : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i /
          alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i = c_reg⁻¹ := by
        have hden : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i =
            c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i := by
          have hlin : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i =
              alg.toCoefficients.gamma (vecMulVec x₀ f₀) i +
              c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i := by
            simp [Coefficients.gamma, map_add, map_smul, smul_eq_mul]
          rw [hlin, h00_g, zero_add]
        have h1_nz : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i ≠ 0 :=
          (hnot_both0 ⟨i, hiR⟩).resolve_left (not_not.mpr h00_g)
        rw [hden, mul_comm c_reg, div_mul_eq_div_div, div_self h1_nz, one_div]
      rw [hdc] at hcol0
      exact (mul_eq_zero.mp hcol0.symm).resolve_left (inv_ne_zero hc_reg)
    have hUi := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_eq.le hx00 hx01 hx10 hx11
      (alg.U i) (hGF i (hR_sub hiR))
    rw [hu0_0] at hUi
    refine ⟨x'₁ ᵥ* alg.U i, ?_⟩
    conv_rhs => rw [hUi]
    ext a b; simp [vecMulVec]
  have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hx00; exact one_ne_zero hx00.symm
  have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at hx11; exact one_ne_zero hx11.symm
  have h0_le4 : I₀.ncard ≤ 4 :=
    (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₀ hx₀_ne I₀
      (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hI₀_pure i hi))).1
  have h1_le4 : I₁.ncard ≤ 4 :=
    (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₁ hx₁_ne I₁
      (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hI₁_pure i hi))).1
  have hsum7 : I₀.ncard + I₁.ncard = 7 := by
    have hs := Set.ncard_union_eq hdisj01 (Set.toFinite I₀) (Set.toFinite I₁)
    rw [← hR_uni, hv7] at hs; exact hs.symm
  have hdiff1 : (G \ R_vis).ncard = 1 := by
    rw [Set.ncard_sdiff hR_sub, hG8, hv7]
  obtain ⟨i_star, hi_eq⟩ := Set.ncard_eq_one.mp hdiff1
  have hi_star_G : i_star ∈ G := (hi_eq ▸ Set.mem_singleton i_star).1
  have hi_star_notR : i_star ∉ R_vis := (hi_eq ▸ Set.mem_singleton i_star).2
  have hG_part0 : G = I₀ ∪ I₁ ∪ {i_star} := by
    rw [← hR_uni, ← hi_eq, Set.union_sdiff_cancel hR_sub]
  have h34_or_43 : (I₀.ncard = 3 ∧ I₁.ncard = 4) ∨ (I₀.ncard = 4 ∧ I₁.ncard = 3) := by omega
  rcases h34_or_43 with ⟨h3, h4⟩ | ⟨h4, h3⟩
  · exact alg.eight_plane_seven_pure_short_actual hl F hF G I₀ I₁ i_star hG8 hGF
      x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hx₀F hx₁F hF_eq hx00 hx01 hx10 hx11 hf00 hf10
      hξ₀_T hξ₁_T hT_span hG_part0 hdisj01
      (fun h0 => hi_star_notR h0.1) (fun h1 => hi_star_notR h1.1)
      h3 h4 hI₀_pure hI₁_pure
      (hvan_out i_star hi_star_G hi_star_notR).1
  · -- Symmetric `(4, 3)` case by swapping `(x₀, f₀, I₀) ↔ (x₁, f₁, I₁)`:
    have hG_part1 : G = I₁ ∪ I₀ ∪ {i_star} := by rw [Set.union_comm I₁ I₀]; exact hG_part0
    have hF_eq1 : F = Submodule.span K ({x₁, x₀} : Set (Fin 3 → K)) := by
      rw [Set.pair_comm]; exact hF_eq
    have hT_span1 : alg.toCoefficients.supportedTests G =
        Submodule.span K ({vecMulVec x₁ f₁, vecMulVec x₀ f₀} : Set (Matrix (Fin 3) (Fin 3) K)) := by
      rw [Set.pair_comm]; exact hT_span
    exact alg.eight_plane_seven_pure_short_actual hl F hF G I₁ I₀ i_star hG8 hGF
      x₁ x₀ x'₁ x'₀ f₁ f₀ z₁ z₀ hx₁F hx₀F hF_eq1 hx11 hx10 hx01 hx00 hf11 hf01
      hξ₁_T hξ₀_T hT_span1 hG_part1 hdisj01.symm
      (fun h1 => hi_star_notR h1.1) (fun h0 => hi_star_notR h0.1)
      h3 h4 hI₁_pure hI₀_pure
      (hvan_out i_star hi_star_G hi_star_notR).2

/-- **Actual `ExactAlgorithm` Reduction of Leaf 2 `(n₀, n₁, m) = (2, 2, 3)` via `RT-P02` Rank-1 Basis `(M_0, M_1, M_*)`**:
    Combines `EightPlaneLeaf2RankOneBasis.rt_p02_three_term_rank_one_basis_change` (which uses
    `M_0 = (x₀ ⊗ u₀) ⊗ V'_0`, `M_1 = (x₁ ⊗ u₁) ⊗ V'_1`, and **unchanged original mixed term**
    `M_* = (alg.U (idx k_star), alg.V (idx k_star))`) with `W62.exactAlgorithm_three_term_pair_basis_change_ep`
    to construct a genuine length-`21` `ExactAlgorithm` `alg'` on the exact same `8`-label plane
    `G ⊆ F ⊗ Y*` with `(alg'.visibleTestLabels G).ncard ≤ 6`. -/
theorem eight_plane_p7_m3_rank_one_reduction_actual
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G I₀ I₁ : Set I) (F : Submodule K (Fin 3 → K))
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv7 : (alg.visibleTestLabels G).ncard = 7)
    (x₀ x₁ f₀ f₁ u₀ u₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hli_x : LinearIndependent K ![x₀, x₁])
    (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hξ₀_T : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁_T : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hT_span : alg.toCoefficients.supportedTests G =
      Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)))
    (hI₀_sub : I₀ ⊆ G) (hI₁_sub : I₁ ⊆ G)
    (hI₀_card : I₀.ncard = 2) (hI₁_card : I₁.ncard = 2)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ ∧
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0)
    (idx : Fin 3 → I) (hidx_inj : Function.Injective idx)
    (hidx_G : ∀ k, idx k ∈ G)
    (hidx_vis : ∀ k, idx k ∈ alg.visibleTestLabels G)
    (hidx_not0 : ∀ k, idx k ∉ I₀) (hidx_not1 : ∀ k, idx k ∉ I₁)
    (hrest_hid : ∀ i ∈ G, i ∉ I₀ → i ∉ I₁ → (∀ k, idx k ≠ i) →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (lam0 lam1 : Fin 3 → K)
    (hU_mix : ∀ k : Fin 3,
      alg.U (idx k) = vecMulVec x₀ (lam0 k • u₀) + vecMulVec x₁ (lam1 k • u₁)) :
    ∃ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (k_star : Fin 3),
      (∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      (alg'.visibleTestLabels G).ncard ≤ 6 ∧
      alg'.U (idx 2) = alg.U (idx k_star) ∧
      alg'.V (idx 2) = alg.V (idx k_star) := by
  obtain ⟨k_star, M, U', V', hU0, hU1, hU2, hV2, _, _, hU'F, hpairs, hzero2_span⟩ :=
    alg.rt_p02_three_term_rank_one_basis_change G I₀ I₁ F x₀ x₁ f₀ f₁ u₀ u₁
      hx₀F hx₁F hli_x hf₀ hf₁ hu₀ hu₁
      ((Coefficients.mem_supportedTests _ _ _).mp hξ₀_T)
      ((Coefficients.mem_supportedTests _ _ _).mp hξ₁_T)
      hI₀_sub hI₁_sub hI₀_card hI₁_card hI₀_pure hI₁_pure
      idx hidx_inj hidx_G hidx_not0 hidx_not1 hrest_hid lam0 lam1 hU_mix
  have hzero2_T : ∀ C ∈ alg.toCoefficients.supportedTests G,
      trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * C) = 0 :=
    fun C hC => hzero2_span C (hT_span ▸ hC)
  -- Reconstruct `alg'` explicitly via the exact formula of `exactAlgorithm_three_term_pair_basis_change_ep`:
  let W' : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
    fun r => ∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k r • alg.W (idx k)
  let U_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then U' h.choose else alg.U i
  let V_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then V' h.choose else alg.V i
  let W_new : I → Matrix (Fin 3) (Fin 3) K := fun i => if h : ∃ k, idx k = i then W' h.choose else alg.W i
  have hUV : ∀ k : Fin 3, U_new (idx k) = U' k ∧ V_new (idx k) = V' k ∧ W_new (idx k) = W' k := fun k => by
    have hk : ∃ r, idx r = idx k := ⟨k, rfl⟩
    have heq : hk.choose = k := hidx_inj hk.choose_spec
    simp [U_new, V_new, W_new, hk, heq]
  have hex : Coefficients.IsExact ⟨U_new, V_new, W_new⟩ := fun A B => by
    rw [alg.exact_formula A B]; change (∑ i : I, _) = ∑ i : I, _
    let S := Finset.univ.image idx
    have hsplit : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
        (∑ k : Fin 3, f (idx k)) + ∑ i ∈ Finset.univ \ S, f i := fun f => by
      have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := f)
      rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
    rw [hsplit (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i),
      hsplit (fun i => (trace (U_new i * A) * trace (V_new i * B)) • W_new i)]
    congr 1
    · let f : Fin 3 → K := fun k => trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)
      have h3 : (∑ r : Fin 3, (trace (U_new (idx r) * A) * trace (V_new (idx r) * B)) • W_new (idx r)) =
          ∑ k : Fin 3, f k • alg.W (idx k) := by
        have hstep1 : (∑ r : Fin 3, (trace (U_new (idx r) * A) * trace (V_new (idx r) * B)) • W_new (idx r)) =
            ∑ r : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
              ((↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [(hUV r).1, (hUV r).2.1, (hUV r).2.2, hpairs A B]
          simp only [f, W', Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [hstep1, Finset.sum_comm]
        have hstep2 : (∑ k : Fin 3, ∑ r : Fin 3, ∑ j : Fin 3,
              ((↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k * f k) • alg.W (idx j)) =
            ∑ k : Fin 3, ∑ j : Fin 3,
              ((∑ r : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k) * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_smul, Finset.sum_mul]
        rw [hstep2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · have h1 := congrFun (congrFun (Units.inv_mul M) k) k
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1; rw [h1, one_mul]
        · intro j _ hjk
          have h0 := congrFun (congrFun (Units.inv_mul M) j) k
          simp only [Matrix.mul_apply, Matrix.one_apply_ne hjk] at h0; rw [h0, zero_mul, zero_smul]
        · intro hm; exact False.elim (hm (Finset.mem_univ k))
      exact h3.symm
    · apply Finset.sum_congr rfl; intro i hi
      have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [U_new, V_new, W_new, hnot]
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨U_new, V_new, W_new⟩, hex⟩
  have hsup : alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G := by
    ext C; simp only [Coefficients.mem_supportedTests]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ => hi (hk ▸ hidx_G k)
      have h0 := h i hi; change trace (W_new i * C) = 0 at h0
      change trace (alg.W i * C) = 0; simp only [W_new, hnot, ↓reduceDIte] at h0; exact h0
    · have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ => hi (hk ▸ hidx_G k)
      change trace (W_new i * C) = 0; simp only [W_new, hnot, ↓reduceDIte]; exact h i hi
  have hvis_sub : alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {idx 2} := by
    intro i hi; rcases hi with ⟨C, hC, hneC⟩; rw [hsup] at hC
    have hne2 : i ≠ idx 2 := fun h2 => by
      subst h2; apply hneC; change trace (W_new (idx 2) * C) = 0
      rw [(hUV 2).2.2]; exact hzero2_T C hC
    refine ⟨?_, fun h2 => hne2 h2⟩
    by_cases hexk : ∃ k, idx k = i
    · obtain ⟨k, rfl⟩ := hexk; exact hidx_vis k
    · refine ⟨C, hC, ?_⟩; change trace (alg.W i * C) ≠ 0
      have hneC' : trace (W_new i * C) ≠ 0 := hneC
      simp only [W_new, hexk, ↓reduceDIte] at hneC'; exact hneC'
  have hnc := Set.ncard_le_ncard hvis_sub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (hidx_vis 2)] at hnc
  refine ⟨alg', k_star, fun i hiG => ?_, hsup, by omega,
    (hUV 2).1.trans hU2, (hUV 2).2.1.trans hV2⟩
  by_cases hexk : ∃ k, idx k = i
  · obtain ⟨k, rfl⟩ := hexk; simpa [alg', (hUV k).1] using hU'F k
  · simpa [alg', U_new, hexk] using hGF i hiG

end SevenPureShortActual

end MMRank.ExactAlgorithm
