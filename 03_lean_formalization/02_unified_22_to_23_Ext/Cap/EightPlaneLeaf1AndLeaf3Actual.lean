import Cap.EightPlaneSevenPureAndTwoRowActual

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section Leaf1AndLeaf3Actual

variable {K I : Type*} [Field K] [Fintype I] [UpstreamW64Capacities K I]

/-- **Unconditional Leaf 1 `δ = 0` Exclusion (`[Infinite K]`)**:
    On an `8`-label first-leg column plane `G ⊆ F ⊗ Y*` at length `21`, there cannot exist a nonzero
    vector `z_star : Fin 3 → K` annihilated on the right by `alg.V i` for all `i ∈ G`. -/
theorem eight_plane_p8_delta_zero_excluded [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (z_star : Fin 3 → K) (hz_ne : z_star ≠ 0)
    (hVz0 : ∀ i ∈ G, alg.V i *ᵥ z_star = 0) :
    False := by
  let φz : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun v => v ⬝ᵥ z_star
      map_add' := fun u w => add_dotProduct u w z_star
      map_smul' := fun c u => by simp [smul_dotProduct] }
  obtain ⟨j0, hj0⟩ : ∃ j : Fin 3, z_star j ≠ 0 := Function.ne_iff.mp hz_ne
  have hsurj : Function.Surjective φz := fun c =>
    ⟨fun j => c * (Pi.single j0 ((z_star j0)⁻¹ : K) : Fin 3 → K) j, by
      change (fun j => c * (Pi.single j0 ((z_star j0)⁻¹ : K) : Fin 3 → K) j) ⬝ᵥ z_star = c
      rw [dotProduct, Finset.sum_eq_single j0
        (fun k _ hk => by simp [hk])
        (fun hm => False.elim (hm (Finset.mem_univ j0)))]
      simp [mul_assoc, inv_mul_cancel₀ hj0]⟩
  have hE2 : finrank K φz.ker = 2 := by
    have hrk := φz.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    omega
  have hGE : ∀ i ∈ G, alg.V i ∈ matricesInto (S := Fin 3) φz.ker := fun i hi => by
    refine ⟨fun r => ⟨alg.V i r, ?_⟩, by ext r c; rfl⟩
    change (alg.V i r) ⬝ᵥ z_star = 0
    simpa [Matrix.mulVec, dotProduct] using congrFun (hVz0 i hi) r
  exact alg.eight_plane_adjacent_V_plane_false hl F φz.ker hF hE2 G hG8 hGF hGE

/-- Direct corollary at `(alg.visibleTestLabels G).ncard = 8`:
    `δ = finrank K (span {alg.V i.1 *ᵥ z_star : i ∈ visibleTestLabels G}) = 0` (`z_star ≠ 0`) is `False`. -/
theorem eight_plane_p8_delta_zero_span_excluded [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv8 : (alg.visibleTestLabels G).ncard = 8)
    (z_star : Fin 3 → K) (hz_ne : z_star ≠ 0)
    (hδ0 : finrank K (Submodule.span K
      (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star)) = 0) :
    False := by
  have hVG : alg.visibleTestLabels G = G :=
    Set.eq_of_subset_of_ncard_le (alg.visibleTestLabels_subset G) (by rw [hG8, hv8])
  have hbot : Submodule.span K
      (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star) = ⊥ :=
    Submodule.finrank_eq_zero.mp hδ0
  refine alg.eight_plane_p8_delta_zero_excluded hl F hF G hG8 hGF z_star hz_ne fun i hiG => ?_
  have hiV : i ∈ alg.visibleTestLabels G := hVG.symm ▸ hiG
  have hmem : alg.V i *ᵥ z_star ∈ (⊥ : Submodule K (Fin 3 → K)) := by
    rw [← hbot]
    exact Submodule.subset_span ⟨⟨i, hiV⟩, rfl⟩
  exact (Submodule.mem_bot K).mp hmem

/-- **Unconditional Leaf 1 `S₀ = 0` / `δ ≥ 2` Pure `(4, 4)` Extraction (`[IsAlgClosed K]`)**:
    When `G.ncard = 8`, `(alg.visibleTestLabels G).ncard = 8`, `finrank (supportedTestImage G) = 2`,
    and the regular second-leg spectral-defect operator `S₀` satisfies `finrank S₀.range = 0`
    (which holds automatically whenever `2 ≤ δ`, since `finrank S₀.range + 6 + δ ≤ 8`),
    `G` partitions into two disjoint `4`-element pure row sets `G = I₀ ∪ I₁` (`|I₀| = |I₁| = 4`). -/
theorem eight_plane_p8_S0_zero_forces_four_four_pure [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv8 : (alg.visibleTestLabels G).ncard = 8)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ : Fin 3 → K)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (c_reg : K) (hc_reg : c_reg ≠ 0)
    (hc : ∀ i : alg.visibleTestLabels G,
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0)
    (S₀ : (alg.visibleTestLabels G → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K)
    (hS0_rk0 : finrank K S₀.range = 0)
    (hS0_cols : ∀ (i : alg.visibleTestLabels G) (j : Fin 3),
      let d_i := alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
        alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
      (S₀ (Pi.single i 1)) j 0 = d_i * (x'₀ ᵥ* alg.U i.1) j ∧
      (S₀ (Pi.single i 1)) j 1 = ((d_i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) :
    ∃ I₀ I₁ : Set I,
      G = I₀ ∪ I₁ ∧ Disjoint I₀ I₁ ∧ I₀.ncard = 4 ∧ I₁.ncard = 4 ∧
      (∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
        alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0) ∧
      (∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ ∧
        alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0) := by
  have hVG : alg.visibleTestLabels G = G :=
    Set.eq_of_subset_of_ncard_le (alg.visibleTestLabels_subset G) (by rw [hG8, hv8])
  have hx₀_ne : x₀ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h00; exact one_ne_zero h00.symm
  have hx₁_ne : x₁ ≠ 0 := fun h => by rw [h, dotProduct_zero] at h11; exact one_ne_zero h11.symm
  have hS0_zero : ∀ w, S₀ w = 0 := fun w =>
    (Submodule.mem_bot K).mp ((Submodule.finrank_eq_zero.mp hS0_rk0) ▸ LinearMap.mem_range_self S₀ w)
  have hpure_each : ∀ i : alg.visibleTestLabels G,
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 = 0 ∨
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 = 0 := by
    intro i
    by_contra hboth
    have h1_nz : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 ≠ 0 := fun h => hboth (Or.inl h)
    have h0_nz : alg.toCoefficients.gamma (vecMulVec x₀ f₀) i.1 ≠ 0 := fun h => hboth (Or.inr h)
    let d_i := alg.toCoefficients.gamma (vecMulVec x₁ f₁) i.1 /
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1
    have hd_ne0 : d_i ≠ 0 := div_ne_zero h1_nz (hc i)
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
      apply h0_nz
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
    have hUi := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
      (alg.U i.1) (hGF i.1 (alg.visibleTestLabels_subset G i.2))
    rw [hu0_0, hu1_0] at hUi
    have hU0 : alg.U i.1 = 0 := by
      rw [hUi]; ext a b; simp [vecMulVec]
    exact U_ne_zero_at_twenty_one alg hl i.1 hU0
  let I₀ : Set I := {i ∈ G | alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0}
  let I₁ : Set I := {i ∈ G | alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0}
  have hdisj : Disjoint I₀ I₁ := Set.disjoint_left.mpr fun i hi0 hi1 => by
    have hiV : i ∈ alg.visibleTestLabels G := by rw [hVG]; exact hi0.1
    apply hc ⟨i, hiV⟩
    have hlin : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i =
        alg.toCoefficients.gamma (vecMulVec x₀ f₀) i +
        c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i := by
      simp [Coefficients.gamma, map_add, map_smul, smul_eq_mul]
    rw [hlin, hi1.2, hi0.2, mul_zero, add_zero]
  have huni : G = I₀ ∪ I₁ := by
    ext i
    constructor
    · intro hiG
      have hiV : i ∈ alg.visibleTestLabels G := hVG.symm ▸ hiG
      rcases hpure_each ⟨i, hiV⟩ with h1 | h0
      · exact Or.inl ⟨hiG, h1⟩
      · exact Or.inr ⟨hiG, h0⟩
    · rintro (hi0 | hi1)
      · exact hi0.1
      · exact hi1.1
  have hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ := by
    rintro i ⟨hiG, h1_0⟩
    have hiV : i ∈ alg.visibleTestLabels G := by rw [hVG]; exact hiG
    have hu1_0 : x'₁ ᵥ* alg.U i = 0 := by
      ext j
      have hcol1 := (hS0_cols ⟨i, hiV⟩ j).2
      rw [hS0_zero] at hcol1
      simp only [Matrix.zero_apply] at hcol1 ⊢
      have hfac : ((alg.toCoefficients.gamma (vecMulVec x₁ f₁) i /
          alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i - c_reg⁻¹) *
          c_reg⁻¹) ≠ 0 := by
        rw [h1_0, zero_div, zero_sub]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hc_reg)) (inv_ne_zero hc_reg)
      exact (mul_eq_zero.mp hcol1.symm).resolve_left hfac
    have hUi := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
      (alg.U i) (hGF i hiG)
    rw [hu1_0] at hUi
    refine ⟨x'₀ ᵥ* alg.U i, ?_⟩
    conv_rhs => rw [hUi]
    ext a b; simp [vecMulVec]
  have hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ := by
    rintro i ⟨hiG, h0_0⟩
    have hiV : i ∈ alg.visibleTestLabels G := by rw [hVG]; exact hiG
    have hu0_0 : x'₀ ᵥ* alg.U i = 0 := by
      ext j
      have hcol0 := (hS0_cols ⟨i, hiV⟩ j).1
      rw [hS0_zero] at hcol0
      simp only [Matrix.zero_apply] at hcol0 ⊢
      have h1_nz : alg.toCoefficients.gamma (vecMulVec x₁ f₁) i ≠ 0 := fun h1_0 => by
        apply hc ⟨i, hiV⟩
        have hlin : alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i =
            alg.toCoefficients.gamma (vecMulVec x₀ f₀) i +
            c_reg * alg.toCoefficients.gamma (vecMulVec x₁ f₁) i := by
          simp [Coefficients.gamma, map_add, map_smul, smul_eq_mul]
        rw [hlin, h0_0, h1_0, mul_zero, add_zero]
      exact (mul_eq_zero.mp hcol0.symm).resolve_left (div_ne_zero h1_nz (hc ⟨i, hiV⟩))
    have hUi := matrix_eq_two_row_vecMulVec F x₀ x₁ x'₀ x'₁ hF_span.le h00 h01 h10 h11
      (alg.U i) (hGF i hiG)
    rw [hu0_0] at hUi
    refine ⟨x'₁ ᵥ* alg.U i, ?_⟩
    conv_rhs => rw [hUi]
    ext a b; simp [vecMulVec]
  have h0_le4 : I₀.ncard ≤ 4 :=
    (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₀ hx₀_ne I₀
      (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hI₀_pure i hi))).1
  have h1_le4 : I₁.ncard ≤ 4 :=
    (alg.column_class_capacity_at_twenty_one rfl rfl rfl hl x₁ hx₁_ne I₁
      (Submodule.span_le.mpr (by rintro _ ⟨i, hi, rfl⟩; exact hI₁_pure i hi))).1
  have hsum8 : I₀.ncard + I₁.ncard = 8 := by
    have hs := Set.ncard_union_eq hdisj (Set.toFinite I₀) (Set.toFinite I₁)
    rw [← huni, hG8] at hs; exact hs.symm
  exact ⟨I₀, I₁, huni, hdisj, by omega, by omega,
    fun i hi => ⟨hI₀_pure i hi, hi.2⟩,
    fun i hi => ⟨hI₁_pure i hi, hi.2⟩⟩

/-- **Unconditional Leaf 2 `δ ≥ 1` Contradiction (`[IsAlgClosed K]`)**:
    When `(alg.visibleTestLabels G).ncard = 7`, `finrank (supportedTestImage G) = 2`, and every
    nonzero common right-kernel vector `z_star` of `supportedTests G` has `1 ≤ δ`,
    `finrank S₀.range + 6 + δ ≤ 7` forces `finrank S₀.range = 0`, which reaches `False`
    unconditionally via `eight_plane_p7_S0_zero_excluded`. -/
theorem eight_plane_p7_delta_pos_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv7 : (alg.visibleTestLabels G).ncard = 7)
    (hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2)
    (hδ_pos : ∀ z_star : Fin 3 → K, z_star ≠ 0 →
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) →
      1 ≤ finrank K (Submodule.span K
        (Set.range fun i : alg.visibleTestLabels G => alg.V i.1 *ᵥ z_star))) :
    False := by
  refine alg.eight_plane_p7_S0_zero_excluded hl F hF G hG8 hGF hv7 hrow2 ?_
  intro x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star c_reg _ _ _ _ _ _ _ _ _ _ _
    hz_ne hf0z hf1z _ _ hT_span _ _ S₀ hbound _
  have hall_z : ∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0 := by
    intro C hC
    rw [hT_span] at hC
    induction hC using Submodule.span_induction with
    | mem M hM =>
      rcases hM with rfl | hM1
      · ext r
        calc
          (vecMulVec x₀ f₀ *ᵥ z_star) r = x₀ r * (f₀ ⬝ᵥ z_star) := by
            simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hf0z, mul_zero]
      · rw [Set.mem_singleton_iff.mp hM1]
        ext r
        calc
          (vecMulVec x₁ f₁ *ᵥ z_star) r = x₁ r * (f₁ ⬝ᵥ z_star) := by
            simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hf1z, mul_zero]
    | zero => simp
    | add M₁ M₂ _ _ ih1 ih2 => rw [Matrix.add_mulVec, ih1, ih2, add_zero]
    | smul r M _ ih => rw [Matrix.smul_mulVec, ih, smul_zero]
  have h1 := hδ_pos z_star hz_ne hall_z
  omega

/-- **Unconditional Leaf 2 Two-Row Defect `m = 2` Reduction to `p' ≤ 6` (`[Infinite K]`)**:
    Given `G.ncard = 8`, `(alg.visibleTestLabels G).ncard = 7`, regular rank-`1` basis `{ξ₀, ξ₁}`,
    pure subsets `I₀, I₁` (`(|I₀|, |I₁|) ∈ {(2, 3), (3, 2)}`), and two distinct mixed visible labels
    `i₁ ≠ i₂` with `alg.V i₂ = c • alg.V i₁` and `alg.U i_k ∈ span {vecMulVec x₀ u₀, vecMulVec x₁ u₁}`,
    constructs a genuine length-`21` `ExactAlgorithm` `alg'` on `G ⊆ F ⊗ Y*` with
    `alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G` AND
    `(alg'.visibleTestLabels G).ncard ≤ 6` (proving via `eight_plane_seven_pure_short_actual` that
    the `ncard = 7` pure-row case is impossible!). -/
theorem eight_plane_p7_two_row_m2_reduction_actual [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G I₀ I₁ : Set I) (i₁ i₂ i_star : I)
    (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv7 : (alg.visibleTestLabels G).ncard = 7)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ u₀ u₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hF_span : F = Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hξ₀_T : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁_T : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hT_span : alg.toCoefficients.supportedTests G =
      Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)))
    (hne12 : i₁ ≠ i₂)
    (hi₁_vis : i₁ ∈ alg.visibleTestLabels G) (hi₂_vis : i₂ ∈ alg.visibleTestLabels G)
    (hR_part : alg.visibleTestLabels G = I₀ ∪ I₁ ∪ {i₁, i₂})
    (hG_part : G = alg.visibleTestLabels G ∪ {i_star})
    (hi_star_not_vis : i_star ∉ alg.visibleTestLabels G)
    (hdisj01 : Disjoint I₀ I₁)
    (hi₁_not0 : i₁ ∉ I₀) (hi₁_not1 : i₁ ∉ I₁)
    (hi₂_not0 : i₂ ∉ I₀) (hi₂_not1 : i₂ ∉ I₁)
    (hcard23 : (I₀.ncard = 2 ∧ I₁.ncard = 3) ∨ (I₀.ncard = 3 ∧ I₁.ncard = 2))
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁)
    (c α₁₁ α₁₂ α₂₁ α₂₂ : K)
    (hV_prop : alg.V i₂ = c • alg.V i₁)
    (hU1 : alg.U i₁ = α₁₁ • vecMulVec x₀ u₀ + α₁₂ • vecMulVec x₁ u₁)
    (hU2 : alg.U i₂ = α₂₁ • vecMulVec x₀ u₀ + α₂₂ • vecMulVec x₁ u₁) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      (∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      (alg'.visibleTestLabels G).ncard ≤ 6 := by
  have hi₁_G : i₁ ∈ G := alg.visibleTestLabels_subset G hi₁_vis
  have hi₂_G : i₂ ∈ G := alg.visibleTestLabels_subset G hi₂_vis
  have hUF_vec : ∀ (x : Fin 3 → K) (hx : x ∈ F) (u : Fin 3 → K),
      (vecMulVec x u).transpose ∈ matricesInto (S := Fin 3) F := fun x hx u =>
    ⟨fun s => ⟨u s • x, Submodule.smul_mem F (u s) hx⟩, by
      ext s j; change u s * x j = x j * u s; exact mul_comm _ _⟩
  obtain ⟨alg', hU'1, hU'2, _, _, hother, hG'F_imp, hT_eq, _, hvis_cases⟩ :=
    exactAlgorithm_two_term_same_V_basis_change_ep alg G F i₁ i₂ hne12 hi₁_G hi₂_G hi₁_vis hi₂_vis
      c hV_prop (vecMulVec x₀ u₀) (vecMulVec x₁ u₁)
      (hUF_vec x₀ hx₀F u₀) (hUF_vec x₁ hx₁F u₁) α₁₁ α₁₂ α₂₁ α₂₂ hU1 hU2
  have hG'F : ∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F :=
    fun i hi => hG'F_imp i hi (hGF i hi)
  refine ⟨alg', hG'F, hT_eq, ?_⟩
  rcases hvis_cases with hsame_vis | hdrop
  · -- Show `alg'.visibleTestLabels G = alg.visibleTestLabels G` (`ncard = 7`) reaches `False`:
    exfalso
    let I'₀ : Set I := insert i₁ I₀
    let I'₁ : Set I := insert i₂ I₁
    have hdisj' : Disjoint I'₀ I'₁ := by
      rw [Set.disjoint_left]
      intro i hi0 hi1
      rcases hi0 with rfl | hi0
      · rcases hi1 with heq | hi1
        · exact hne12 heq
        · exact hi₁_not1 hi1
      · rcases hi1 with rfl | hi1
        · exact hi₂_not0 hi0
        · exact Set.disjoint_left.mp hdisj01 hi0 hi1
    have hG_part' : G = I'₀ ∪ I'₁ ∪ {i_star} := by
      rw [hG_part]
      ext i
      simp only [I'₀, I'₁, hR_part, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hi_star_not0' : i_star ∉ I'₀ := by
      rintro (rfl | hi0)
      · exact hi_star_not_vis hi₁_vis
      · exact hi_star_not_vis (by rw [hR_part]; exact Or.inl (Or.inl hi0))
    have hi_star_not1' : i_star ∉ I'₁ := by
      rintro (rfl | hi1)
      · exact hi_star_not_vis hi₂_vis
      · exact hi_star_not_vis (by rw [hR_part]; exact Or.inl (Or.inr hi1))
    have hI'₀_pure : ∀ i ∈ I'₀, alg'.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ := by
      rintro i (rfl | hi0)
      · rw [hU'1]; exact ⟨u₀, rfl⟩
      · have hne1 : i ≠ i₁ := fun h => hi₁_not0 (h ▸ hi0)
        have hne2 : i ≠ i₂ := fun h => hi₂_not0 (h ▸ hi0)
        rw [(hother i hne1 hne2).1]
        exact hI₀_pure i hi0
    have hI'₁_pure : ∀ i ∈ I'₁, alg'.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ := by
      rintro i (rfl | hi1)
      · rw [hU'2]; exact ⟨u₁, rfl⟩
      · have hne1 : i ≠ i₁ := fun h => hi₁_not1 (h ▸ hi1)
        have hne2 : i ≠ i₂ := fun h => hi₂_not1 (h ▸ hi1)
        rw [(hother i hne1 hne2).1]
        exact hI₁_pure i hi1
    have hξ₀_T' : vecMulVec x₀ f₀ ∈ alg'.toCoefficients.supportedTests G := hT_eq.symm ▸ hξ₀_T
    have hξ₁_T' : vecMulVec x₁ f₁ ∈ alg'.toCoefficients.supportedTests G := hT_eq.symm ▸ hξ₁_T
    have hT_span' : alg'.toCoefficients.supportedTests G =
        Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)) :=
      hT_eq.trans hT_span
    have hi_star_not_vis' : i_star ∉ alg'.visibleTestLabels G := hsame_vis.symm ▸ hi_star_not_vis
    have hi_star_ξ0' : alg'.toCoefficients.gamma (vecMulVec x₀ f₀) i_star = 0 :=
      Classical.not_not.mp fun hnz => hi_star_not_vis' ⟨vecMulVec x₀ f₀, hξ₀_T', hnz⟩
    have hi_star_ξ1' : alg'.toCoefficients.gamma (vecMulVec x₁ f₁) i_star = 0 :=
      Classical.not_not.mp fun hnz => hi_star_not_vis' ⟨vecMulVec x₁ f₁, hξ₁_T', hnz⟩
    have hc0' : I'₀.ncard = I₀.ncard + 1 := Set.ncard_insert_of_notMem hi₁_not0 (Set.toFinite I₀)
    have hc1' : I'₁.ncard = I₁.ncard + 1 := Set.ncard_insert_of_notMem hi₂_not1 (Set.toFinite I₁)
    rcases hcard23 with ⟨h2, h3⟩ | ⟨h3, h2⟩
    · exact alg'.eight_plane_seven_pure_short_actual hl F hF G I'₀ I'₁ i_star hG8 hG'F
        x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ hx₀F hx₁F hF_span h00 h01 h10 h11 hf00 hf10
        hξ₀_T' hξ₁_T' hT_span' hG_part' hdisj' hi_star_not0' hi_star_not1'
        (by omega) (by omega) hI'₀_pure hI'₁_pure hi_star_ξ0'
    · have hG_part1' : G = I'₁ ∪ I'₀ ∪ {i_star} := by rw [Set.union_comm I'₁ I'₀]; exact hG_part'
      have hF_span1 : F = Submodule.span K ({x₁, x₀} : Set (Fin 3 → K)) := by
        rw [Set.pair_comm]; exact hF_span
      have hT_span1' : alg'.toCoefficients.supportedTests G =
          Submodule.span K ({vecMulVec x₁ f₁, vecMulVec x₀ f₀} : Set (Matrix (Fin 3) (Fin 3) K)) := by
        rw [Set.pair_comm]; exact hT_span'
      exact alg'.eight_plane_seven_pure_short_actual hl F hF G I'₁ I'₀ i_star hG8 hG'F
        x₁ x₀ x'₁ x'₀ f₁ f₀ z₁ z₀ hx₁F hx₀F hF_span1 h11 h10 h01 h00 hf11 hf01
        hξ₁_T' hξ₀_T' hT_span1' hG_part1' hdisj'.symm hi_star_not1' hi_star_not0'
        (by omega) (by omega) hI'₁_pure hI'₀_pure hi_star_ξ1'
  · omega

/-- **Unconditional Leaf 3 (`p ≤ 6`) `3 + 3` Physical Atom & Active Hidden `z_*`-Axis Theorem (`[IsAlgClosed K]`)**:
    On any `8`-label column plane `G ⊆ F ⊗ Y*` at length `21` with `(alg.visibleTestLabels G).ncard ≤ 6`:
    - `finrank K (alg.toCoefficients.supportedTestImage G) = 2` (`six_visible_forces_row_dimension_two`),
    - `finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2` (`eight_plane_shared_image_excluded`),
    - `(alg.visibleTestLabels G).ncard = 6` and `(G \ alg.visibleTestLabels G).ncard = 2`,
    - `supportedTests G = span {A, B}` splits `visibleTestLabels G` into two disjoint `3`-term
      `ThreeTermPhysicalAtom`s `A, B`,
    - on the common right-kernel axis `z_star ≠ 0` of `supportedTests G`, every visible label satisfies
      `alg.V i *ᵥ z_star = 0`, while **at least one** of the two hidden labels `h ∈ G \ visibleTestLabels G`
      satisfies `alg.V h *ᵥ z_star ≠ 0`! -/
theorem eight_plane_p6_atoms_and_hidden_axis_actual [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv6 : (alg.visibleTestLabels G).ncard ≤ 6) :
    finrank K (alg.toCoefficients.supportedTestImage G) = 2 ∧
    finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 ∧
    (alg.visibleTestLabels G).ncard = 6 ∧
    (G \ alg.visibleTestLabels G).ncard = 2 ∧
    ∃ (A B : Matrix (Fin 3) (Fin 3) K) (z_star : Fin 3 → K),
      A ∈ alg.toCoefficients.supportedTests G ∧
      B ∈ alg.toCoefficients.supportedTests G ∧
      A.rank = 1 ∧ B.rank = 1 ∧ LinearIndependent K ![A, B] ∧
      alg.toCoefficients.supportedTests G = Submodule.span K {A, B} ∧
      alg.ThreeTermPhysicalAtom A ∧ alg.ThreeTermPhysicalAtom B ∧
      {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
      {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
      Disjoint {i | alg.toCoefficients.gamma A i ≠ 0} {i | alg.toCoefficients.gamma B i ≠ 0} ∧
      {i | alg.toCoefficients.gamma A i ≠ 0} ∪ {i | alg.toCoefficients.gamma B i ≠ 0} =
        alg.visibleTestLabels G ∧
      z_star ≠ 0 ∧
      (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z_star = 0) ∧
      (∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0) ∧
      (∃ h ∈ G \ alg.visibleTestLabels G, alg.V h *ᵥ z_star ≠ 0) := by
  have hrow2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2 :=
    alg.six_visible_forces_row_dimension_two hl F hF G hG8 hGF hv6
  obtain ⟨_, _, _, _, hcol_le2, _⟩ := alg.eight_labels_actual_tests_and_axis hl F hF G hG8 hGF
  have hcol_not1 : ¬ finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) ≤ 1 :=
    alg.eight_plane_shared_image_excluded hl F hF G hG8 hGF
  have hcol2 : finrank K (matrixColumnSpan (alg.toCoefficients.supportedTests G)) = 2 := by omega
  obtain ⟨A, B, hA_T, hB_T, hrA, hrB, hli_AB, hT_span, hAtomA, hAtomB, hcA, hcB, hdisj,
    huni, hhid2, _⟩ :=
    alg.eight_plane_six_visible_two_physical_atoms hl F hF G hG8 hGF hv6
  have hv_eq6 : (alg.visibleTestLabels G).ncard = 6 := by
    have hs := Set.ncard_union_eq hdisj
      (Set.toFinite {i | alg.toCoefficients.gamma A i ≠ 0})
      (Set.toFinite {i | alg.toCoefficients.gamma B i ≠ 0})
    rw [huni, hcA, hcB] at hs
    exact hs
  obtain ⟨_, _, _, _, f₀, f₁, _, _, z_star, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hz_ne, _, _, hall_z, _, _, _⟩ :=
    alg.eight_plane_regular_rank_one_basis_of_row_dim_two hl F hF G hG8 hGF hrow2
  have hAtom_kill : ∀ (M : Matrix (Fin 3) (Fin 3) K),
      M ∈ alg.toCoefficients.supportedTests G →
      alg.ThreeTermPhysicalAtom M →
      ∀ i ∈ {i | alg.toCoefficients.gamma M i ≠ 0}, alg.V i *ᵥ z_star = 0 := by
    intro M hM_T hAtom i hi
    rcases hAtom with ⟨p, s, hp, _, hps, _, hVspan, _, _⟩
    have hMz : M *ᵥ z_star = 0 := hall_z M hM_T
    rw [← hps] at hMz
    obtain ⟨j_p, hjp⟩ : ∃ j : Fin 3, p j ≠ 0 := Function.ne_iff.mp hp
    have hsz : s ⬝ᵥ z_star = 0 := by
      have hj := congrFun hMz j_p
      have hcalc : (vecMulVec p s *ᵥ z_star) j_p = p j_p * (s ⬝ᵥ z_star) := by
        simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hcalc] at hj
      exact (mul_eq_zero.mp hj).resolve_left hjp
    have hVi_mem : (alg.V i).transpose ∈ fixedColumnSpace (Q := Fin 3) s := by
      rw [← hVspan]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    rcases hVi_mem with ⟨w, hw⟩
    ext r
    have hrow_r : alg.V i r = w r • s := by
      ext c
      have hcr := congrFun (congrFun hw c) r
      simpa [Matrix.transpose_apply, vecMulVec, mul_comm] using hcr.symm
    change (alg.V i r) ⬝ᵥ z_star = 0
    rw [hrow_r, smul_dotProduct, smul_eq_mul, hsz, mul_zero]
  have hvis_kill : ∀ i ∈ alg.visibleTestLabels G, alg.V i *ᵥ z_star = 0 := by
    intro i hi
    rw [← huni] at hi
    rcases hi with hiA | hiB
    · exact hAtom_kill A hA_T hAtomA i hiA
    · exact hAtom_kill B hB_T hAtomB i hiB
  have hhid_active : ∃ h ∈ G \ alg.visibleTestLabels G, alg.V h *ᵥ z_star ≠ 0 := by
    by_contra hall_hid
    refine alg.eight_plane_p8_delta_zero_excluded hl F hF G hG8 hGF z_star hz_ne fun i hiG => ?_
    by_cases hiV : i ∈ alg.visibleTestLabels G
    · exact hvis_kill i hiV
    · exact Classical.not_not.mp fun hnz => hall_hid ⟨i, ⟨hiG, hiV⟩, hnz⟩
  exact ⟨hrow2, hcol2, hv_eq6, hhid2, A, B, z_star, hA_T, hB_T, hrA, hrB, hli_AB, hT_span,
    hAtomA, hAtomB, hcA, hcB, hdisj, huni, hz_ne, hall_z, hvis_kill, hhid_active⟩

end Leaf1AndLeaf3Actual

end MMRank.ExactAlgorithm
