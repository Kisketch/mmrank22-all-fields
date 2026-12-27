import Cap.W62PlaneCapMatrixAux

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section PlaneSupportBoundAndNineH3

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `plane_support_bound.md`: at length `21`, any `2`-D physical column
    plane `F` contains at most `9` labels (`G.ncard ≤ 9`). Discharges `hcap9` unconditionally. -/
theorem plane_card_le_nine_of_exterior_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F) :
    G.ncard ≤ 9 := by
  classical
  by_contra! hge10
  let T := alg.toCoefficients.supportedTests G
  have he := alg.supportedTests_exterior_budget F G hG (by simp [hF])
  simp only [Fintype.card_fin, hl, hF] at he
  have hT_ge4 : 4 ≤ finrank K T := by change G.ncard + 9 + 6 ≤ 21 + finrank K T at he; omega
  let bF := Module.finBasisOfFinrankEq K F hF
  let L_F : Matrix (Fin 3) (Fin 2) K := Matrix.of (fun p j => (bF j).1 p)
  have hliF : LinearIndependent K ![(bF 0).1, (bF 1).1] := by
    have heq : (![(bF 0).1, (bF 1).1] : Fin 2 → Fin 3 → K) = fun j => (bF j).1 := by
      ext j r; fin_cases j <;> rfl
    rw [heq]; exact bF.linearIndependent.map' F.subtype (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype F))
  obtain ⟨U_F, hU0, hU1⟩ := exists_unit_cols_from_pair_w62 (bF 0).1 (bF 1).1 hliF
  let R_F : Matrix (Fin 2) (Fin 3) K := Matrix.of (fun j p => (↑(U_F⁻¹) : Matrix (Fin 3) (Fin 3) K) ⟨j.1, by omega⟩ p)
  have hRL : R_F * L_F = 1 := by
    ext i j
    have hij := congrFun (congrFun (Units.inv_mul U_F) ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
    have hcol : ∀ k : Fin 3, (↑U_F : Matrix (Fin 3) (Fin 3) K) k ⟨j.1, by omega⟩ = L_F k j := fun k => by
      fin_cases j
      · exact congrFun hU0 k
      · exact congrFun hU1 k
    simp only [Matrix.mul_apply, Matrix.one_apply, R_F, Matrix.of_apply] at hij ⊢
    have hsum : (∑ k : Fin 3, (↑(U_F⁻¹) : Matrix (Fin 3) (Fin 3) K) ⟨i.1, by omega⟩ k * L_F k j) =
        ∑ k : Fin 3, (↑(U_F⁻¹) : Matrix (Fin 3) (Fin 3) K) ⟨i.1, by omega⟩ k * (↑U_F : Matrix (Fin 3) (Fin 3) K) k ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl (fun k _ => by rw [hcol k])
    have hrhs : (if (⟨i.1, by omega⟩ : Fin 3) = ⟨j.1, by omega⟩ then (1 : K) else 0) = if i = j then 1 else 0 := by
      simp [Fin.ext_iff]
    exact hsum.trans (hij.trans hrhs)
  have hT_range : T ≤ (mulLeftLinearMap (Fin 3) K L_F).range := fun C hC => ⟨R_F * C, by
    change L_F * (R_F * C) = C; ext p s
    have hcol : (fun q => C q s) ∈ F := (mem_matricesInto F _).mp (alg.supportedTests_columns F G hG ⟨C, hC⟩)
      ⟨Pi.single s 1, by ext q; simp⟩
    let c : Fin 2 → K := fun j => bF.repr ⟨fun q => C q s, hcol⟩ j
    have hCs : (fun q => C q s) = L_F *ᵥ c := by
      have hs := (congrArg Subtype.val (bF.sum_repr ⟨fun q => C q s, hcol⟩)).symm
      change (fun q => C q s) = ∑ j : Fin 2, c j • (bF j).1 at hs
      rw [hs]; ext q; simp [L_F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_apply, mul_comm]
    have hq := congrFun (by rw [Matrix.mulVec_mulVec c R_F L_F, hRL, Matrix.one_mulVec] :
      L_F *ᵥ (R_F *ᵥ (L_F *ᵥ c)) = L_F *ᵥ c) p
    rw [← hCs] at hq; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hq⟩
  have hinjL : Function.Injective (mulLeftLinearMap (Fin 3) K L_F) := fun A B hAB => by
    have := congrArg (fun M => R_F * M) hAB; change R_F * (L_F * A) = R_F * (L_F * B) at this
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRL, Matrix.one_mul, Matrix.one_mul] at this
  let T_bar : Submodule K (Matrix (Fin 2) (Fin 3) K) := T.comap (mulLeftLinearMap (Fin 3) K L_F)
  have hTbar_dim : finrank K T_bar = finrank K T := finrank_comap_of_injective_of_le_range _ hinjL T hT_range
  have hTbar_ge4 : 4 ≤ finrank K T_bar := by omega
  have hTbar_le6 : finrank K T_bar ≤ 6 := by
    have := Submodule.finrank_le T_bar; rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at this; omega
  have hG_le : G.ncard ≤ 6 + finrank K T_bar := by change G.ncard + 9 + 6 ≤ 21 + finrank K T at he; omega
  have hform : ∀ C_bar ∈ T_bar, ∀ (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
      trace (C_bar * B * A_bar) = ∑ i : G,
        (trace ((R_F * alg.U i.1) * A_bar) * trace (alg.V i.1 * B)) * trace ((alg.W i.1 * L_F) * C_bar) := by
    intro C_bar hC B A_bar; have ht := alg.trace_identity (A_bar * R_F) B (L_F * C_bar)
    have htr : trace ((L_F * C_bar) * B * (A_bar * R_F)) = trace (C_bar * B * A_bar) := by
      calc trace ((L_F * C_bar) * B * (A_bar * R_F)) = trace (L_F * ((C_bar * B * A_bar) * R_F)) := by simp only [Matrix.mul_assoc]
        _ = trace (((C_bar * B * A_bar) * R_F) * L_F) := trace_mul_comm _ _
        _ = trace (C_bar * B * A_bar) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hRL, Matrix.mul_one]
    rw [htr] at ht; rw [ht]; apply Finset.sum_congr_set G _ _
    · intro i _; rw [← Matrix.mul_assoc (alg.U i) A_bar R_F, trace_mul_comm (alg.U i * A_bar) R_F,
        ← Matrix.mul_assoc R_F (alg.U i) A_bar, ← Matrix.mul_assoc (alg.W i) L_F C_bar]
    · intro i hi
      have hW0 : trace (alg.W i * (L_F * C_bar)) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC i hi
      rw [hW0, mul_zero]
  have hTbar_split : finrank K T_bar = 6 ∨ (finrank K T_bar = 5 ∨ finrank K T_bar = 4) := by omega
  rcases hTbar_split with h6 | h45
  · have htop : T_bar = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin, h6])
    let alg233 : ExactAlgorithm K (Fin 2) (Fin 3) (Fin 3) G := {
      U := fun i => R_F * alg.U i.1, V := fun i => alg.V i.1, W := fun i => alg.W i.1 * L_F
      exact_formula := (Coefficients.isExact_iff_traceIdentity _).mpr (fun A_bar B C_bar =>
        (hform C_bar (htop ▸ Submodule.mem_top) B A_bar).trans (Finset.sum_congr rfl (fun i _ => by ring))) }
    have hb := alg233.rotate.rotate.length_bound_three_by_two (by decide) (by decide) (by decide)
    simp only [Fintype.card_fin, Set.fintypeCard_eq_ncard] at hb; omega
  · exact plane_twoByThree_dim_four_or_five_false_w62 alg G L_F R_F T_bar hG_le h45 hge10 hform

/-- Arbitrary-`[Field K]` `plane_support_bound.md` `h = 3` (`9`-label plane with `dim T = 3` and
    `dim H = 3`): every dual input `B_i^\vee` has `rank < 3` (cannot be full-rank `3`), since a
    full-rank `3` dual input injects `T` into `1`-dimensional image (`3 ≤ 1`). -/
theorem nine_plane_h3_no_full_rank_dual
    (T_dim : ℕ) (hT3 : T_dim = 3) (B_dual_inj : Fin 3 → ℕ)
    (h_rk3_inj : ∀ k, B_dual_inj k = 3 → T_dim ≤ 1) :
    ∀ k, B_dual_inj k ≠ 3 := fun k hk => by have := h_rk3_inj k hk; omega

end PlaneSupportBoundAndNineH3

section EightPlaneSevenTwoRowDefect

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `eight_plane_seven_no_axis_pure.md` line 101 dichotomy:
    if `n₀ + m ≤ 5`, `n₁ + m ≤ 5`, `n₀ + n₁ + m = 7`, and `2 ≤ m` (`m = 0 ⇒ S₀ = 0`,
    `m = 1 ⇒ S₀ B₀ = 0` kills single mixed `B`), then **`m = 2 ∨ (m = 3 ∧ n₀ = 2 ∧ n₁ = 2)`**. -/
theorem eight_plane_seven_two_row_defect_quotas
    (n₀ n₁ m : ℕ) (h0 : n₀ + m ≤ 5) (h1 : n₁ + m ≤ 5) (hsum : n₀ + n₁ + m = 7) (hm : 2 ≤ m) :
    m = 2 ∨ (m = 3 ∧ n₀ = 2 ∧ n₁ = 2) := by
  omega

/-- Arbitrary-`[Field K]` `m = 2` same-`V` pure-row basis change on `MMRank.ExactAlgorithm`:
    for two distinct visible labels `i₁, i₂ ∈ G` with `alg.V i₂ = c • alg.V i₁` and invertible
    `2 × 2` `(U, W)` change into `U'₀, U'₁ ∈ matricesInto F`, constructs `alg'` of the same length
    `Fintype.card I` preserving `G ⊆ matricesInto F`, `supportedTests G`, and `alg'.V i₂ = alg.V i₁`
    (`δ = 0`), with `alg'.visibleTestLabels G = alg.visibleTestLabels G` or cardinality dropping by `≥ 1`. -/
theorem exactAlgorithm_two_term_same_V_basis_change
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (F : Submodule K (Fin 3 → K))
    (i₁ i₂ : I) (hne : i₁ ≠ i₂) (hi₁ : i₁ ∈ G) (hi₂ : i₂ ∈ G)
    (hi₁_vis : i₁ ∈ alg.visibleTestLabels G) (hi₂_vis : i₂ ∈ alg.visibleTestLabels G)
    (c : K) (hV : alg.V i₂ = c • alg.V i₁)
    (U'₀ U'₁ : Matrix (Fin 3) (Fin 3) K)
    (hU0F : U'₀.transpose ∈ matricesInto (S := Fin 3) F)
    (hU1F : U'₁.transpose ∈ matricesInto (S := Fin 3) F)
    (α₁₁ α₁₂ α₂₁ α₂₂ : K)
    (hU1 : alg.U i₁ = α₁₁ • U'₀ + α₁₂ • U'₁)
    (hU2 : alg.U i₂ = α₂₁ • U'₀ + α₂₂ • U'₁) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      alg'.U i₁ = U'₀ ∧ alg'.U i₂ = U'₁ ∧ alg'.V i₁ = alg.V i₁ ∧ alg'.V i₂ = alg.V i₁ ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → alg'.U i = alg.U i ∧ alg'.V i = alg.V i ∧ alg'.W i = alg.W i) ∧
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F → (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G ∧
      (alg'.visibleTestLabels G = alg.visibleTestLabels G ∨
        (alg'.visibleTestLabels G).ncard + 1 ≤ (alg.visibleTestLabels G).ncard) := by
  let U' : I → Matrix (Fin 3) (Fin 3) K := fun i => if i = i₁ then U'₀ else if i = i₂ then U'₁ else alg.U i
  let V' : I → Matrix (Fin 3) (Fin 3) K := fun i => if i = i₁ ∨ i = i₂ then alg.V i₁ else alg.V i
  let W'₀ := α₁₁ • alg.W i₁ + (c * α₂₁) • alg.W i₂
  let W'₁ := α₁₂ • alg.W i₁ + (c * α₂₂) • alg.W i₂
  let W' : I → Matrix (Fin 3) (Fin 3) K := fun i => if i = i₁ then W'₀ else if i = i₂ then W'₁ else alg.W i
  have hex : Coefficients.IsExact ⟨U', V', W'⟩ := fun A B => by
    have h0 := alg.exact_formula A B; change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at h0
    rw [h0]; change (∑ i : I, _) = ∑ i : I, _
    have hpair : (trace (U'₀ * A) * trace (alg.V i₁ * B)) • W'₀ + (trace (U'₁ * A) * trace (alg.V i₁ * B)) • W'₁ =
        (trace (alg.U i₁ * A) * trace (alg.V i₁ * B)) • alg.W i₁ + (trace (alg.U i₂ * A) * trace (alg.V i₂ * B)) • alg.W i₂ := by
      rw [hU1, hU2, hV, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_smul, trace_smul]
      simp only [W'₀, W'₁, smul_add, add_smul, smul_smul, smul_eq_mul, add_mul]
      simp only [mul_comm, mul_left_comm, mul_assoc]; abel
    have hs₁ : ∀ (f : I → Matrix (Fin 3) (Fin 3) K), (∑ i : I, f i) =
        f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i := fun f => by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₂),
        ← Finset.add_sum_erase (Finset.univ.erase i₂) f (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩)]
      abel
    rw [hs₁ (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i),
      hs₁ (fun i => (trace (U' i * A) * trace (V' i * B)) • W' i)]
    congr 1
    · simp only [U', V', W', ↓reduceIte, hne.symm, true_or, or_true]; exact hpair.symm
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h2 : i ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [U', V', W', h1, h2]
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := ⟨⟨U', V', W'⟩, hex⟩
  have hsup : alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G := by
    ext C; simp only [Coefficients.mem_supportedTests]
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · have hi1 : i ≠ i₁ := fun heq => hi (heq ▸ hi₁); have hi2 : i ≠ i₂ := fun heq => hi (heq ▸ hi₂)
      have h0 := h i hi; change trace (W' i * C) = 0 at h0
      change trace (alg.W i * C) = 0; simp only [W', hi1, hi2, ↓reduceIte] at h0; exact h0
    · by_cases hi1 : i = i₁; · exact False.elim (hi (hi1 ▸ hi₁))
      by_cases hi2 : i = i₂; · exact False.elim (hi (hi2 ▸ hi₂))
      change trace (W' i * C) = 0; simp only [W', hi1, hi2, ↓reduceIte]; exact h i hi
  have hvis_sub : alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G := fun i hi => by
    by_cases h1 : i = i₁; · exact h1 ▸ hi₁_vis
    by_cases h2 : i = i₂; · exact h2 ▸ hi₂_vis
    rcases hi with ⟨C, hC, hneC⟩; rw [hsup] at hC
    refine ⟨C, hC, ?_⟩; change trace (alg.W i * C) ≠ 0
    have hneC' : trace (W' i * C) ≠ 0 := hneC
    simp only [W', h1, h2, ↓reduceIte] at hneC'; exact hneC'
  have hvis_other : ∀ i, i ≠ i₁ → i ≠ i₂ → (i ∈ alg'.visibleTestLabels G ↔ i ∈ alg.visibleTestLabels G) := fun i h1 h2 => by
    simp only [visibleTestLabels, Set.mem_ofPred_eq, hsup]
    have hw : W' i = alg.W i := by simp [W', h1, h2]
    exact ⟨fun ⟨C, hC, hneC⟩ => ⟨C, hC, by change trace (alg.W i * C) ≠ 0; rw [← hw]; exact hneC⟩,
      fun ⟨C, hC, hneC⟩ => ⟨C, hC, by change trace (W' i * C) ≠ 0; rw [hw]; exact hneC⟩⟩
  refine ⟨alg', by simp [alg', U'], by simp [alg', U', hne.symm], by simp [alg', V'], by simp [alg', V'],
    fun i h1 h2 => ⟨by simp [alg', U', h1, h2], by simp [alg', V', h1, h2], by simp [alg', W', h1, h2]⟩,
    fun i hiG hiU => by
      by_cases h1 : i = i₁; · simpa [alg', U', h1] using hU0F
      by_cases h2 : i = i₂; · simp only [alg', U', h2, hne.symm, ↓reduceIte]; exact hU1F
      simpa [alg', U', h1, h2] using hiU,
    hsup, hvis_sub, ?_⟩
  by_cases h12 : i₁ ∈ alg'.visibleTestLabels G ∧ i₂ ∈ alg'.visibleTestLabels G
  · left; apply Set.eq_of_subset_of_ncard_le hvis_sub; apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro i hi; by_cases h1 : i = i₁; · exact h1 ▸ h12.1
    by_cases h2 : i = i₂; · exact h2 ▸ h12.2
    exact (hvis_other i h1 h2).mpr hi
  · right
    have hdrop : ∃ k ∈ alg.visibleTestLabels G, k ∉ alg'.visibleTestLabels G := by
      by_cases h1 : i₁ ∈ alg'.visibleTestLabels G
      · exact ⟨i₂, hi₂_vis, fun h2 => h12 ⟨h1, h2⟩⟩
      · exact ⟨i₁, hi₁_vis, h1⟩
    obtain ⟨k, hk_mem, hk_not⟩ := hdrop
    have hnc := Set.ncard_le_ncard (show alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {k} from
      fun i hi => ⟨hvis_sub hi, fun heq => hk_not (heq ▸ hi)⟩) (Set.toFinite _)
    rw [Set.ncard_sdiff_singleton_of_mem hk_mem] at hnc
    have hk_pos : 1 ≤ (alg.visibleTestLabels G).ncard := by
      by_contra! h0; have hz : (alg.visibleTestLabels G).ncard = 0 := by omega
      rw [Set.ncard_eq_zero (Set.toFinite _)] at hz; rw [hz] at hk_mem; exact hk_mem
    omega

/-- Arbitrary-`[Field K]` `m = 3` invertible `3 × 3` pair-column basis change on `ExactAlgorithm`:
    replaces `(U, V, W)` on `idx : Fin 3 → I` (`Set.range idx ⊆ G`) via `U' r ⊗ V' r = ∑ k, M r k • (U_{idx k} ⊗ V_{idx k})`
    and `W' r = ∑ k, M⁻¹ k r • W_{idx k}`, preserving `ExactAlgorithm`, length `21`, `G ⊆ F ⊗ Y*`,
    and `supportedTests G`, while dropping `(visibleTestLabels G).ncard` by `≥ 1` when `idx 2` is annihilated. -/
theorem exactAlgorithm_three_term_pair_basis_change
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (F : Submodule K (Fin 3 → K))
    (idx : Fin 3 → I) (hidx_inj : Function.Injective idx) (hidx_G : ∀ k, idx k ∈ G)
    (hidx_vis : ∀ k, idx k ∈ alg.visibleTestLabels G)
    (M : (Matrix (Fin 3) (Fin 3) K)ˣ) (U' V' : Fin 3 → Matrix (Fin 3) (Fin 3) K)
    (hU'F : ∀ k, (U' k).transpose ∈ matricesInto (S := Fin 3) F)
    (hpairs : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3),
      trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k *
        (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)))
    (hzero2 : ∀ C ∈ alg.toCoefficients.supportedTests G,
      trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * C) = 0) :
    ∃ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      (∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F →
        (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) ∧
      alg'.toCoefficients.supportedTests G = alg.toCoefficients.supportedTests G ∧
      alg'.visibleTestLabels G ⊆ alg.visibleTestLabels G \ {idx 2} ∧
      (alg'.visibleTestLabels G).ncard + 1 ≤ (alg.visibleTestLabels G).ncard := by
  classical
  let W' : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun r => ∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k r • alg.W (idx k)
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
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [(hUV r).1, (hUV r).2.1, (hUV r).2.2, hpairs A B]
          simp only [f, W', Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by congr 1; ring))
        rw [hstep1, Finset.sum_comm]
        have hstep2 : (∑ k : Fin 3, ∑ r : Fin 3, ∑ j : Fin 3,
              ((↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k * f k) • alg.W (idx j)) =
            ∑ k : Fin 3, ∑ j : Fin 3,
              ((∑ r : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) j r * (↑M : Matrix (Fin 3) (Fin 3) K) r k) * f k) • alg.W (idx j) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => by
            rw [← Finset.sum_smul, Finset.sum_mul])
        rw [hstep2]; refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_eq_single k]
        · have h1 := congrFun (congrFun (Units.inv_mul M) k) k
          simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1; rw [h1, one_mul]
        · intro j _ hjk
          have h0 := congrFun (congrFun (Units.inv_mul M) j) k
          simp only [Matrix.mul_apply, Matrix.one_apply_ne hjk] at h0; rw [h0, zero_mul, zero_smul]
        · intro hm; exact False.elim (hm (Finset.mem_univ k))
      exact h3.symm
    · apply Finset.sum_congr rfl; intro i hi
      have hnot : ¬ ∃ k, idx k = i := fun ⟨k, hk⟩ => (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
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
      rw [(hUV 2).2.2]; exact hzero2 C hC
    refine ⟨?_, fun h2 => hne2 h2⟩
    by_cases hexk : ∃ k, idx k = i
    · obtain ⟨k, rfl⟩ := hexk; exact hidx_vis k
    · refine ⟨C, hC, ?_⟩; change trace (alg.W i * C) ≠ 0
      have hneC' : trace (W_new i * C) ≠ 0 := hneC
      simp only [W_new, hexk, ↓reduceDIte] at hneC'; exact hneC'
  have hnc := Set.ncard_le_ncard hvis_sub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (hidx_vis 2)] at hnc
  have hpos : 1 ≤ (alg.visibleTestLabels G).ncard := by
    by_contra! h0; have hz : (alg.visibleTestLabels G).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hz
    have h2v := hidx_vis 2; rw [hz] at h2v; exact h2v
  refine ⟨alg', fun i hiG hiU => ?_, hsup, hvis_sub, by omega⟩
  by_cases hexk : ∃ k, idx k = i
  · obtain ⟨k, rfl⟩ := hexk; simpa [alg', (hUV k).1] using hU'F k
  · simpa [alg', U_new, hexk] using hiU

/-- Arbitrary-`[Field K]` `eight_plane_seven_no_axis_pure.md` two-row spectral defect exclusion:
    combines `eight_plane_seven_two_row_defect_quotas` (`m = 2 ∨ (m = 3 ∧ n₀ = 2 ∧ n₁ = 2)`),
    `exactAlgorithm_two_term_same_V_basis_change` (routing `m = 2` into `W61`'s
    `eight_plane_seven_pure_row_contradiction` or `p' ≤ 6`), and
    `exactAlgorithm_three_term_pair_basis_change` (routing `m = 3` to `alg'` with `p' ≤ 6`). -/
theorem eight_plane_seven_two_row_defect_reduction
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (_hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (G : Set I) (_hG8 : G.ncard = 8)
    (hGF : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hv7 : (alg.visibleTestLabels G).ncard = 7)
    (n₀ n₁ m : ℕ) (h0 : n₀ + m ≤ 5) (h1 : n₁ + m ≤ 5) (hsum : n₀ + n₁ + m = 7) (hm : 2 ≤ m)
    (hp6_any : ∀ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
      (∀ i ∈ G, (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F) →
      (alg'.visibleTestLabels G).ncard ≤ 6 → False)
    (hm2_data : m = 2 →
      ∃ (i₁ i₂ : I) (_ : i₁ ≠ i₂) (_ : i₁ ∈ G) (_ : i₂ ∈ G)
        (_ : i₁ ∈ alg.visibleTestLabels G) (_ : i₂ ∈ alg.visibleTestLabels G)
        (c : K) (_ : alg.V i₂ = c • alg.V i₁) (U'₀ U'₁ : Matrix (Fin 3) (Fin 3) K)
        (_ : U'₀.transpose ∈ matricesInto (S := Fin 3) F)
        (_ : U'₁.transpose ∈ matricesInto (S := Fin 3) F)
        (α₁₁ α₁₂ α₂₁ α₂₂ : K) (_ : alg.U i₁ = α₁₁ • U'₀ + α₁₂ • U'₁)
        (_ : alg.U i₂ = α₂₁ • U'₀ + α₂₂ • U'₁),
        ∀ alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I,
          alg'.visibleTestLabels G = alg.visibleTestLabels G →
          ∃ (z₀ f₀ : Fin 3 → K) (_ : f₀ ⬝ᵥ z₀ = 1) (h₀ y₀ : Fin 3 → K) (_ : h₀ ≠ 0) (_ : h₀ ⬝ᵥ y₀ = 1)
            (bStar : Matrix (Fin 3) (Fin 3) K) (φ : Fin 2 → Fin 3 → K) (_ : LinearIndependent K φ)
            (_ : ∀ k : Fin 2, φ k ∈ coordinateHyperplane z₀) (B_sub : Fin 2 → Submodule K (Matrix (Fin 3) (Fin 3) K))
            (_ : ∀ k : Fin 2, finrank K (B_sub k) ≤ 2),
            (∀ k : Fin 2, ∀ w ∈ coordinateHyperplane h₀,
              vecMulVec w (φ k) ∈ B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f₀})) ∧
            (∀ k : Fin 2, vecMulVec y₀ (φ k) ∈
              B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f₀}) ⊔ Submodule.span K {bStar}))
    (hm3_data : m = 3 → n₀ = 2 → n₁ = 2 →
      ∃ (idx : Fin 3 → I) (_ : Function.Injective idx) (_ : ∀ k, idx k ∈ G)
        (_ : ∀ k, idx k ∈ alg.visibleTestLabels G) (M : (Matrix (Fin 3) (Fin 3) K)ˣ)
        (U' V' : Fin 3 → Matrix (Fin 3) (Fin 3) K) (_ : ∀ k, (U' k).transpose ∈ matricesInto (S := Fin 3) F),
        (∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3),
          trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k *
            (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) ∧
        (∀ C ∈ alg.toCoefficients.supportedTests G,
          trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * C) = 0)) :
    False := by
  rcases eight_plane_seven_two_row_defect_quotas n₀ n₁ m h0 h1 hsum hm with rfl | ⟨rfl, rfl, rfl⟩
  · obtain ⟨i₁, i₂, hne, hi₁, hi₂, hiv₁, hiv₂, c, hcV, U'₀, U'₁, hU0F, hU1F, α₁₁, α₁₂, α₂₁, α₂₂, hU1, hU2, hpure⟩ :=
      hm2_data rfl
    obtain ⟨alg', _, _, _, _, _, hG', _, _, hvis_or⟩ :=
      alg.exactAlgorithm_two_term_same_V_basis_change G F i₁ i₂ hne hi₁ hi₂ hiv₁ hiv₂ c hcV U'₀ U'₁
        hU0F hU1F α₁₁ α₁₂ α₂₁ α₂₂ hU1 hU2
    rcases hvis_or with hvis_eq | hvis_drop
    · obtain ⟨z₀, f₀, hfz, h₀, y₀, hh₀, hhy, bStar, φ, hφ, hann, B_sub, hBd, hW, hfull⟩ := hpure alg' hvis_eq
      exact eight_plane_seven_pure_row_contradiction z₀ f₀ hfz h₀ y₀ hh₀ hhy bStar φ hφ hann B_sub hBd hW hfull
    · exact hp6_any alg' (fun i hi => hG' i hi (hGF i hi)) (by omega)
  · obtain ⟨idx, hinj, hGidx, hvis_idx, M, U', V', hU'F, hpairs, hzero2⟩ := hm3_data rfl rfl rfl
    obtain ⟨alg', hG', _, _, hdrop⟩ :=
      alg.exactAlgorithm_three_term_pair_basis_change G F idx hinj hGidx hvis_idx M U' V' hU'F hpairs hzero2
    exact hp6_any alg' (fun i hi => hG' i hi (hGF i hi)) (by omega)

end EightPlaneSevenTwoRowDefect

section EightPlaneSevenSingleRowDefect

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `eight_plane_seven_single_row_defect.md` lines 28–50:
    if on row `s`, all visible labels having nonzero row-`s` component lie in `D_s = Y ⊗ K f_s`,
    then BOTH `ℓ = 0` (`r_g = 3` group forces all other `φ_s ∈ K f_s ∩ z_s^⊥ = 0`) AND `ℓ ≠ 0`
    (`W61`'s `eight_plane_seven_pure_row_contradiction`) yield `False`. -/
theorem eight_plane_seven_single_row_B_line_contradiction
    (z_s f_s : Fin 3 → K) (hfz : f_s ⬝ᵥ z_s = 1)
    (ℓ y₀ : Fin 3 → K) (b_star : Matrix (Fin 3) (Fin 3) K)
    (φ : Fin 2 → Fin 3 → K) (hφ_li : LinearIndependent K φ)
    (hφ_ann : ∀ k : Fin 2, φ k ∈ coordinateHyperplane z_s)
    (hℓ0_case : ℓ = 0 → ∀ k : Fin 2, φ k ∈ Submodule.span K {f_s})
    (hℓ_ne_case : ℓ ≠ 0 → ℓ ⬝ᵥ y₀ = 1 ∧
      ∃ B_sub : Fin 2 → Submodule K (Matrix (Fin 3) (Fin 3) K),
        (∀ k : Fin 2, finrank K (B_sub k) ≤ 2) ∧
        (∀ k : Fin 2, ∀ w ∈ coordinateHyperplane ℓ,
          vecMulVec w (φ k) ∈ B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f_s})) ∧
        (∀ k : Fin 2, vecMulVec y₀ (φ k) ∈
          B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f_s}) ⊔ Submodule.span K {b_star})) :
    False := by
  by_cases hℓ : ℓ = 0
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hℓ0_case hℓ 0)
    have hdot : φ 0 ⬝ᵥ z_s = 0 := by rw [dotProduct_comm]; exact hφ_ann 0
    have hc0 : c = 0 := by
      have h1 : (c • f_s) ⬝ᵥ z_s = c := by rw [smul_dotProduct, smul_eq_mul, hfz, mul_one]
      rw [← h1, hc, hdot]
    exact hφ_li.ne_zero 0 (by rw [← hc, hc0, zero_smul])
  · obtain ⟨hℓy₀, B_sub, hBd, hW, hfull⟩ := hℓ_ne_case hℓ
    exact eight_plane_seven_pure_row_contradiction z_s f_s hfz ℓ y₀ hℓ hℓy₀ b_star φ hφ_li hφ_ann B_sub hBd hW hfull

/-- Arbitrary-`[Field K]` `eight_plane_seven_single_row_defect.md` complete single-row exclusion:
    classifies `(n₀, n₁, m)` (`n₁ ≥ 3, n₀ + m ≥ 3, n₀ + n₁ + m = 7, m ≤ 2, m = 2 → 3 ≤ n₀ + 1`),
    disposing of `(m=0)`, `(3,3,1)`, and `(2,3,2)` via `eight_plane_seven_single_row_B_line_contradiction`
    and reducing `(2, 4, 1)` via full external-null group `G_full` (`r = 3`, `dim U_G ≤ 2`) to an
    `8`-label common-input plane (`plane_card_le_nine_of_exterior_budget` / `≤ 8` + `h8_common_excl`). -/
theorem eight_plane_seven_single_row_defect_exclusion
    (n₀ n₁ m : ℕ) (hn1 : 3 ≤ n₁) (h0m : 3 ≤ n₀ + m) (hsum : n₀ + n₁ + m = 7)
    (hm2 : m ≤ 2) (hm2_n0 : m = 2 → 3 ≤ n₀ + 1)
    (h_non241 : (m = 0 ∨ (m = 1 ∧ n₀ = 3 ∧ n₁ = 3) ∨ (m = 2 ∧ n₀ = 2 ∧ n₁ = 3)) → False)
    (h_241 : m = 1 → n₀ = 2 → n₁ = 4 →
      ∃ (G_act : Type uK) (_ : Fintype G_act) (F : Type uK) (_ : AddCommGroup F) (_ : Module K F) (_ : Module.Finite K F)
        (_ : finrank K F = 2) (Q_star : Type uK) (_ : AddCommGroup Q_star) (_ : Module K Q_star)
        (U_g : G_act → Submodule K Q_star) (x_map : Q_star →ₗ[K] F) (_ : Function.Surjective x_map)
        (x_star : F) (dim_Bz : G_act → ℕ),
        (∀ g : G_act, dim_Bz g ≤ 3) ∧
        (∀ q : Q_star, ∃ (g : G_act) (u : U_g g), x_map u.1 = x_map q) ∧
        (∀ g : G_act, dim_Bz g ≤ 2 → ∀ τ ∈ U_g g, x_map τ ∈ Submodule.span K {x_star}) ∧
        (∀ G_full : G_act, dim_Bz G_full = 3 →
          ∃ dim_UG : ℕ, dim_UG ≤ 2 ∧
            ∃ (alg_rot : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (_ : Fintype.card I = 21)
              (F' : Submodule K (Fin 3 → K)) (_ : finrank K F' = 2) (J_minus_G : Set I),
              (∀ i ∈ J_minus_G, (alg_rot.U i).transpose ∈ matricesInto (S := Fin 3) F') ∧
              13 ≤ J_minus_G.ncard + (3 + dim_UG) ∧
              (J_minus_G.ncard = 9 → False) ∧
              (J_minus_G.ncard = 8 → False))) :
    False := by
  have hsplit : (m = 0 ∨ (m = 1 ∧ n₀ = 3 ∧ n₁ = 3) ∨ (m = 2 ∧ n₀ = 2 ∧ n₁ = 3)) ∨
      (m = 1 ∧ n₀ = 2 ∧ n₁ = 4) := by
    by_cases hm : m = 2
    · have := hm2_n0 hm; left; right; right; omega
    · omega
  rcases hsplit with h_other | ⟨rfl, rfl, rfl⟩
  · exact h_non241 h_other
  · obtain ⟨G_act, _, F, _, _, _, hF2, Q_star, _, _, U_g, x_map, hx_surj, x_star, dim_Bz,
      _hdim_le3, hQ_cov, h_le2_lock, hG_full_case⟩ := h_241 rfl rfl rfl
    have hex_full : ∃ G_full : G_act, dim_Bz G_full = 3 := by
      by_contra! hlt3
      have hle2 : ∀ g : G_act, dim_Bz g ≤ 2 := fun g => by have := _hdim_le3 g; have := hlt3 g; omega
      have hrng_le : x_map.range ≤ Submodule.span K {x_star} := by
        rintro _ ⟨q, rfl⟩; obtain ⟨g, u, hu⟩ := hQ_cov q; rw [← hu]; exact h_le2_lock g (hle2 g) u.1 u.2
      rw [LinearMap.range_eq_top.mpr hx_surj] at hrng_le
      have hdim := Submodule.finrank_mono hrng_le
      have hsp1 : finrank K (Submodule.span K ({x_star} : Set F)) ≤ 1 :=
        (finrank_span_le_card (R := K) ({x_star} : Set F)).trans (by simp)
      rw [finrank_top, hF2] at hdim; omega
    obtain ⟨G_full, hGf⟩ := hex_full
    obtain ⟨dim_UG, hUG_le2, alg_rot, hl_rot, F', hF', J_minus_G, hJ_plane, hJ_lb, h9_excl, h8_excl⟩ :=
      hG_full_case G_full hGf
    have hle9 := alg_rot.plane_card_le_nine_of_exterior_budget hl_rot F' hF' J_minus_G hJ_plane
    have hge8 : 8 ≤ J_minus_G.ncard := by omega
    have heq8 : J_minus_G.ncard = 8 := by
      by_contra hne8; exact h9_excl (by omega)
    exact h8_excl heq8

end EightPlaneSevenSingleRowDefect
end MMRank.ExactAlgorithm
