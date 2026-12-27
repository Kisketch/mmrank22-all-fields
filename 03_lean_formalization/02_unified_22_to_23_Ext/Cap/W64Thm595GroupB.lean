import Cap.W64Thm595GroupA

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module

private theorem row2_exit_w64 (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [Module.Finite k X] (p : X →ₗ[k] (Fin 2 → k)) (h : finrank k X = 2)
    (hs : ¬ Function.Surjective p) : p.ker ≠ ⊥ := by
  intro hp
  have he : finrank k X = finrank k (Fin 2 → k) := by
    rw [h,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact hs ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (LinearMap.ker_eq_bot.mp hp))

open scoped Classical BigOperators

universe uK

section GroupBExclusionsW64

variable {K : Type uK} [Field K]

/-- Arbitrary-`[Field K]` elimination of `Group B` (`S1+A2_3c`: `sDir = [e₀,e₁,e₀+e₁]`, `aDir = [e₀,e₁,e₀+e₁]`). -/
theorem thm59_5_group_b_3c_exclusion_w64 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (G : Set I) (hG9 : G.ncard = 9)
    (G_part : Fin 3 → Set I) (hGp_sub : ∀ k, G_part k ⊆ G)
    (hGp_disj : Pairwise (fun k₁ k₂ => Disjoint (G_part k₁) (G_part k₂)))
    (hGp_card : ∀ k, (G_part k).ncard = 3)
    (hU_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ y : Fin 3 → K,
      alg.U i = vecMulVec (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k) y)
    (hV_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ w : Fin 3 → K,
      alg.V i = vecMulVec w (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k)) : False := by
  let aDir : Fin 3 → (Fin 3 → K) := ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1]
  let E01 : Matrix (Fin 3) (Fin 3) K := Matrix.single 0 1 1
  let E20 : Matrix (Fin 3) (Fin 3) K := Matrix.single 2 0 1
  let E21 : Matrix (Fin 3) (Fin 3) K := Matrix.single 2 1 1
  let A_c : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {E01, E20, E21}
  have hAc3 : finrank K A_c = 3 := span_three_single_finrank_w64 (0, 1) (2, 0) (2, 1) (by decide) (by decide) (by decide)
  have hAc_A0 : ∀ A ∈ A_c, A *ᵥ Pi.single 2 (1 : K) = 0 := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> ext r <;> fin_cases r <;> simp [E01, E20, E21, Matrix.mulVec, dotProduct, Matrix.single_apply, Fin.sum_univ_three]
    | zero => ext r; simp
    | add _ _ _ _ ih1 ih2 => rw [Matrix.add_mulVec, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [Matrix.smul_mulVec, ih, smul_zero]
  have hAc_disj : A_c ⊓ Submodule.span K (Set.range fun k : Fin 3 =>
      vecMulVec (aDir k) (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k)) = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨hMc, hMp⟩
    have hc : M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 1 0 = 0 := by
      clear hMp; induction hMc using Submodule.span_induction with
      | mem x hx => rcases hx with rfl | rfl | rfl <;> simp [E01, E20, E21]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
      | smul s _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
    have h02 : ∀ r, M r 2 = 0 := fun r => by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 M hMc) r
    have h_eq : M 0 1 = M 1 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
      clear hMc h02 hc; induction hMp using Submodule.span_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; fin_cases k <;> simp [aDir, vecMulVec, Pi.single_apply]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
      | smul s _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
    exact (Submodule.mem_bot K).mpr (Matrix.ext fun r c => by
      fin_cases r <;> fin_cases c <;>
        simp [hc.1, hc.2.1, hc.2.2, h_eq.1, h_eq.2.1, h_eq.2.2, h02 0, h02 1, h02 2])
  obtain ⟨U_J, b_J, W_J, v_J, G_op, T_rem, hJ12, hv_nz, hker3, hU_inj, hrel_Ac, hBe2,
    h_Trem_eq, h_Trem_rows, hG_vec2⟩ := thm59_5_shared_bridge_w64 alg hl G hG9 G_part hGp_sub hGp_disj hGp_card
    aDir hU_vec hV_vec A_c hAc_A0 hAc_disj
  have hG_row0 : ∀ k A v r, aDir k r = 0 → (G_op k A v) r = 0 := fun k A v r hr => by
    obtain ⟨vec, hv⟩ := hG_vec2 k A v; rw [hv r, hr, zero_smul]
  have hG2_eq : ∀ A v, (G_op 2 A v) 0 = (G_op 2 A v) 1 := fun A v => by
    obtain ⟨vec, hv⟩ := hG_vec2 2 A v; rw [hv 0, hv 1]; simp [aDir]
  have hA_col : ∀ A ∈ A_c, A 0 0 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0 := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> simp [E01, E20, E21]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
    | smul c _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
  have hRow : ∀ A ∈ A_c, ∀ b₀ b₁ : Fin 3 → K,
      (T_rem A (rowsB3W64 b₀ b₁)) 0 = A 0 1 • b₁ - (G_op 0 A b₀) 0 - (G_op 2 A (b₀ + b₁)) 0 ∧
      (T_rem A (rowsB3W64 b₀ b₁)) 1 = -(G_op 1 A b₁) 1 - (G_op 2 A (b₀ + b₁)) 1 ∧
      (T_rem A (rowsB3W64 b₀ b₁)) 2 = A 2 0 • b₀ + A 2 1 • b₁ := fun A hA b₀ b₁ => by
    have ⟨hc0, hc10, hc11⟩ := hA_col A hA; have hr := h_Trem_rows A b₀ b₁
    have hg01 : (G_op 0 A b₀) 1 = 0 := hG_row0 0 A b₀ 1 (by simp [aDir])
    have hg02 : (G_op 0 A b₀) 2 = 0 := hG_row0 0 A b₀ 2 (by simp [aDir])
    have hg10 : (G_op 1 A b₁) 0 = 0 := hG_row0 1 A b₁ 0 (by simp [aDir])
    have hg12 : (G_op 1 A b₁) 2 = 0 := hG_row0 1 A b₁ 2 (by simp [aDir])
    have hg22 : (G_op 2 A (b₀ + b₁)) 2 = 0 := hG_row0 2 A (b₀ + b₁) 2 (by simp [aDir])
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun hr 0
      change (T_rem A (rowsB3W64 b₀ b₁)) 0 = (A * rowsB3W64 b₀ b₁) 0 - ((G_op 0 A) b₀) 0 - ((G_op 1 A) b₁) 0 - ((G_op 2 A) (b₀ + b₁)) 0 at h0
      rw [row_of_mul_rowsB3_w64, hc0, hg10, zero_smul, zero_add, sub_zero] at h0; exact h0
    · have h1 := congrFun hr 1
      change (T_rem A (rowsB3W64 b₀ b₁)) 1 = (A * rowsB3W64 b₀ b₁) 1 - ((G_op 0 A) b₀) 1 - ((G_op 1 A) b₁) 1 - ((G_op 2 A) (b₀ + b₁)) 1 at h1
      rw [row_of_mul_rowsB3_w64, hc10, hc11, hg01, zero_smul, zero_smul, add_zero, sub_zero, zero_sub] at h1; exact h1
    · have h2 := congrFun hr 2
      change (T_rem A (rowsB3W64 b₀ b₁)) 2 = (A * rowsB3W64 b₀ b₁) 2 - ((G_op 0 A) b₀) 2 - ((G_op 1 A) b₁) 2 - ((G_op 2 A) (b₀ + b₁)) 2 at h2
      rw [row_of_mul_rowsB3_w64, hg02, hg12, hg22, sub_zero, sub_zero, sub_zero] at h2; exact h2
  have h_P1 : ∀ A ∈ A_c, A ≠ 0 → ∀ w ≠ 0, ∃ b₀ b₁ : Fin 3 → K, T_rem A (rowsB3W64 b₀ b₁) *ᵥ w ≠ 0 := by
    intro A hA hAne w hw; by_contra! hkill
    have hkill_r : ∀ b₀ b₁ r, (T_rem A (rowsB3W64 b₀ b₁)) r ⬝ᵥ w = 0 := fun b₀ b₁ r => congrFun (hkill b₀ b₁) r
    have h20 : A 2 0 = 0 := by
      obtain ⟨b₀, hb₀⟩ := exists_dotProduct_eq_one w hw
      have h2 := hkill_r b₀ 0 2; rw [(hRow A hA b₀ 0).2.2, smul_zero, add_zero, smul_dotProduct, smul_eq_mul, hb₀, mul_one] at h2; exact h2
    have h21 : A 2 1 = 0 := by
      obtain ⟨b₁, hb₁⟩ := exists_dotProduct_eq_one w hw
      have h2 := hkill_r 0 b₁ 2; rw [(hRow A hA 0 b₁).2.2, smul_zero, zero_add, smul_dotProduct, smul_eq_mul, hb₁, mul_one] at h2; exact h2
    have h01 : A 0 1 ≠ 0 := fun hx => hAne (Matrix.ext fun r c => by
      have ⟨hc0, hc10, hc11⟩ := hA_col A hA
      have hA2 : ∀ r, A r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A hA) r
      fin_cases r <;> fin_cases c <;> simp [hc0, hc10, hc11, h20, h21, hx, hA2 0, hA2 1, hA2 2])
    have hg2w : ∀ u₀ : Fin 3 → K, (G_op 2 A u₀) 1 ⬝ᵥ w = 0 := fun u₀ => by
      have mat_row0 : ((0 : Matrix (Fin 3) (Fin 3) K) 1) = 0 := rfl
      have h1 := hkill_r u₀ 0 1; rw [(hRow A hA u₀ 0).2.1, map_zero, mat_row0, neg_zero, zero_sub, add_zero, neg_dotProduct, neg_eq_zero] at h1; exact h1
    have hg0w : ∀ u₀ : Fin 3 → K, (G_op 0 A u₀) 0 ⬝ᵥ w = 0 := fun u₀ => by
      have h0 := hkill_r u₀ 0 0
      rw [(hRow A hA u₀ 0).1, smul_zero, zero_sub, add_zero, hG2_eq, sub_dotProduct,
        hg2w u₀, sub_zero, neg_dotProduct, neg_eq_zero] at h0
      exact h0
    obtain ⟨b₁, hb₁⟩ := exists_dotProduct_eq_one w hw
    have mat_row0 : ((0 : Matrix (Fin 3) (Fin 3) K) 0) = 0 := rfl
    have h0 := hkill_r 0 b₁ 0
    rw [(hRow A hA 0 b₁).1, map_zero, mat_row0, zero_add, sub_dotProduct, sub_dotProduct,
      zero_dotProduct, sub_zero, show (G_op 2 A b₁) 0 ⬝ᵥ w = 0 from hG2_eq A b₁ ▸ hg2w b₁, sub_zero,
      smul_dotProduct, smul_eq_mul, hb₁, mul_one] at h0
    exact h01 h0
  have h_all2 : ∀ A ∈ A_c, A ≠ 0 →
      2 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))) := by
    intro A hA hAne
    let S_A := Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))
    by_cases h2 : A 2 0 ≠ 0 ∨ A 2 1 ≠ 0
    · rcases h2 with h20 | h21
      · exact (span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0))
          (fun u => Submodule.subset_span ⟨((A 2 0)⁻¹ • u, 0), rfl⟩) 2
          (fun u => by rw [(hRow A hA _ 0).2.2, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h20, one_smul])).trans' (by decide)
      · exact (span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)))
          (fun u => Submodule.subset_span ⟨(0, (A 2 1)⁻¹ • u), rfl⟩) 2
          (fun u => by rw [(hRow A hA 0 _).2.2, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ h21, one_smul])).trans' (by decide)
    · push Not at h2; by_contra! hle1
      have hM2_zero : ∀ M ∈ S_A, M 2 = 0 := fun M hM => by
        induction hM using Submodule.span_induction with
        | mem _ h => obtain ⟨⟨b₀, b₁⟩, rfl⟩ := h; dsimp only; rw [(hRow A hA b₀ b₁).2.2, h2.1, h2.2, zero_smul, zero_smul, add_zero]
        | zero => rfl
        | add x y _ _ ih1 ih2 => change x 2 + y 2 = (0 : Fin 3 → K); rw [ih1, ih2, add_zero]
        | smul c x _ ih => change c • (x 2) = (0 : Fin 3 → K); rw [ih, smul_zero]
      have hkill_ex : ∃ w : Fin 3 → K, w ≠ 0 ∧ ∀ M ∈ S_A, M *ᵥ w = 0 := by
        by_cases h0 : S_A = ⊥
        · exact ⟨Pi.single 0 1, fun hz => one_ne_zero (congrFun hz 0), fun M hM => by
            have hM0 : M = 0 := (Submodule.mem_bot K).mp (h0 ▸ hM); rw [hM0, Matrix.zero_mulVec]⟩
        · obtain ⟨M₀, hM₀_mem, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
          have hsp : S_A = Submodule.span K {M₀} := eq_span_singleton_of_mem_of_finrank_eq_one (by
            have := Submodule.finrank_eq_zero.not.mpr h0; have hle1' : finrank K S_A < 2 := hle1; omega) hM₀_mem hM₀_ne
          have hker_ne : M₀.mulVecLin.ker ≠ ⊥ := fun hk => by
            have hd := M₀.mulVecLin.finrank_range_add_finrank_ker
            rw [hk, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
            have hle_rng : M₀.mulVecLin.range ≤ (LinearMap.proj 2 : (Fin 3 → K) →ₗ[K] K).ker := by
              rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; change (M₀ *ᵥ v) 2 = 0
              have := hM2_zero M₀ hM₀_mem; simp [Matrix.mulVec, dotProduct, this]
            have hle2 : finrank K M₀.mulVecLin.range ≤ 2 := by
              have h1 := Submodule.finrank_mono hle_rng
              have hkd := (LinearMap.proj 2 : (Fin 3 → K) →ₗ[K] K).finrank_range_add_finrank_ker
              have hsurj : Function.Surjective (LinearMap.proj 2 : (Fin 3 → K) →ₗ[K] K) := fun c => ⟨Pi.single 2 c, by simp⟩
              rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hkd
              omega
            omega
          obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
          refine ⟨w, hw_ne, fun M hM => ?_⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsp ▸ hM)
          rw [Matrix.smul_mulVec]; change c • (M₀.mulVecLin w) = 0; rw [LinearMap.mem_ker.mp hw_ker, smul_zero]
      obtain ⟨w, hw_ne, hw_kill⟩ := hkill_ex
      obtain ⟨b₀, b₁, hne⟩ := h_P1 A hA hAne w hw_ne
      exact hne (hw_kill _ (Submodule.subset_span ⟨(b₀, b₁), rfl⟩))
  have h_row2_3 : ∀ A ∈ A_c, (A 2 0 ≠ 0 ∨ A 2 1 ≠ 0) →
      3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))) := by
    intro A hA h2
    rcases h2 with h20 | h21
    · exact span_surj_row_ge3_w64 _ (fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0))
        (fun u => Submodule.subset_span ⟨((A 2 0)⁻¹ • u, 0), rfl⟩) 2
        (fun u => by rw [(hRow A hA _ 0).2.2, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h20, one_smul])
    · exact span_surj_row_ge3_w64 _ (fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)))
        (fun u => Submodule.subset_span ⟨(0, (A 2 1)⁻¹ • u), rfl⟩) 2
        (fun u => by rw [(hRow A hA 0 _).2.2, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ h21, one_smul])
  have h_P2_two3 : ∀ A_b : Fin 3 → A_c, LinearIndependent K A_b →
      ∃ p₁ p₂ : Fin 3, p₁ ≠ p₂ ∧
        3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p₁).1 (rowsB3W64 b.1 b.2)))) ∧
        3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p₂).1 (rowsB3W64 b.1 b.2)))) := by
    intro A_b hAb_li
    have hnot2 : ∀ p₁ p₂ : Fin 3, p₁ ≠ p₂ → ((A_b p₁).1 2 0 = 0 ∧ (A_b p₁).1 2 1 = 0) →
        ((A_b p₂).1 2 0 = 0 ∧ (A_b p₂).1 2 1 = 0) → False := by
      intro p₁ p₂ hp12 h1 h2
      have hzero : ∀ q : A_c, q = A_b p₁ ∨ q = A_b p₂ → q.1 = (q.1 0 1) • E01 := fun q hq' => by
        have ⟨hc0, hc10, hc11⟩ := hA_col q.1 q.2
        have h2q : q.1 2 0 = 0 ∧ q.1 2 1 = 0 := by rcases hq' with rfl | rfl <;> assumption
        have hA2 : ∀ r, q.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 q.1 q.2) r
        ext r c; fin_cases r <;> fin_cases c <;> simp [hc0, hc10, hc11, h2q.1, h2q.2, hA2 0, hA2 1, hA2 2, E01]
      have hli2 : LinearIndependent K ![(A_b p₁).1, (A_b p₂).1] := by
        rw [Fintype.linearIndependent_iff]; intro f hf i
        have h0 := Fintype.linearIndependent_iff.mp hAb_li (fun q => if q = p₁ then f 0 else if q = p₂ then f 1 else 0)
          (Subtype.ext (by
            have hs : (∑ q : Fin 3, (if q = p₁ then f 0 else if q = p₂ then f 1 else 0) • (A_b q).1) = f 0 • (A_b p₁).1 + f 1 • (A_b p₂).1 := by
              fin_cases p₁ <;> fin_cases p₂ <;> first | contradiction | (simp [Fin.sum_univ_three]; try abel)
            change (∑ q : Fin 3, (if q = p₁ then f 0 else if q = p₂ then f 1 else 0) • (A_b q).1) = 0
            rw [hs]; simpa [Fin.sum_univ_two] using hf))
        fin_cases i; exact (by simpa [hp12] using h0 p₁); exact (by simpa [hp12.symm] using h0 p₂)
      have hle : Submodule.span K (Set.range ![(A_b p₁).1, (A_b p₂).1]) ≤ Submodule.span K {E01} := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; change _ ∈ Submodule.span K {E01}; rw [Submodule.mem_span_singleton]
        fin_cases k
        · exact ⟨(A_b p₁).1 0 1, (hzero (A_b p₁) (Or.inl rfl)).symm⟩
        · exact ⟨(A_b p₂).1 0 1, (hzero (A_b p₂) (Or.inr rfl)).symm⟩
      have hd := Submodule.finrank_mono hle
      rw [finrank_span_eq_card hli2, Fintype.card_fin] at hd
      have h1' := (finrank_span_singleton (K := K) (show E01 ≠ 0 from fun hz =>
        (one_ne_zero : (1 : K) ≠ 0) (by simpa [E01] using congrFun (congrFun hz 0) 1))).le
      omega
    by_cases h0 : (A_b 0).1 2 0 = 0 ∧ (A_b 0).1 2 1 = 0
    · refine ⟨1, 2, by decide, h_row2_3 _ (A_b 1).2 (by by_contra! h1; exact hnot2 0 1 (by decide) h0 h1),
        h_row2_3 _ (A_b 2).2 (by by_contra! h2; exact hnot2 0 2 (by decide) h0 h2)⟩
    · by_cases h1 : (A_b 1).1 2 0 = 0 ∧ (A_b 1).1 2 1 = 0
      · exact ⟨0, 2, by decide, h_row2_3 _ (A_b 0).2 (not_and_or.mp h0), h_row2_3 _ (A_b 2).2 (by by_contra! h2; exact hnot2 1 2 (by decide) h1 h2)⟩
      · exact ⟨0, 1, by decide, h_row2_3 _ (A_b 0).2 (not_and_or.mp h0), h_row2_3 _ (A_b 1).2 (not_and_or.mp h1)⟩
  have h_row2_kill : ∀ (S_H : Submodule K (Matrix (Fin 3) (Fin 3) K)), finrank K S_H ≤ 3 →
      ∀ A ∈ A_c, (A 2 0 ≠ 0 ∨ A 2 1 ≠ 0) → (∀ b₀ b₁, T_rem A (rowsB3W64 b₀ b₁) ∈ S_H) →
      E01 ∈ A_c → (∀ b₀ b₁, T_rem E01 (rowsB3W64 b₀ b₁) ∈ S_H) → False := by
    intro S_H hdim3 A hA h2 hAmem hE01 hEmem
    have hex_f : ∃ f : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) K,
        (∃ L : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K, (∀ u, L u = f u) ∧ ∀ u, f u ∈ S_H) ∧
        ∀ u, (f u) 2 = u := by
      rcases h2 with h20 | h21
      · refine ⟨fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0),
          ⟨{ toFun := fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0),
             map_add' := fun u₁ u₂ => by
               have h := rowsB3_add_w64 ((A 2 0)⁻¹ • u₁) 0 ((A 2 0)⁻¹ • u₂) (0 : Fin 3 → K); rw [add_zero] at h
               change T_rem A (rowsB3W64 ((A 2 0)⁻¹ • (u₁ + u₂)) 0) = _; rw [smul_add, h, map_add]
             map_smul' := fun c u => by
               have h := rowsB3_smul_w64 c ((A 2 0)⁻¹ • u) (0 : Fin 3 → K); rw [smul_zero] at h
               change T_rem A (rowsB3W64 ((A 2 0)⁻¹ • (c • u)) 0) = _; rw [smul_comm, h, map_smul]; rfl },
           fun _ => rfl, fun u => hAmem _ 0⟩,
          fun u => by dsimp only; rw [(hRow A hA _ 0).2.2, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h20, one_smul]⟩
      · refine ⟨fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)),
          ⟨{ toFun := fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)),
             map_add' := fun u₁ u₂ => by
               have h := rowsB3_add_w64 (0 : Fin 3 → K) ((A 2 1)⁻¹ • u₁) 0 ((A 2 1)⁻¹ • u₂); rw [zero_add] at h
               change T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • (u₁ + u₂))) = _; rw [smul_add, h, map_add]
             map_smul' := fun c u => by
               have h := rowsB3_smul_w64 c (0 : Fin 3 → K) ((A 2 1)⁻¹ • u); rw [smul_zero] at h
               change T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • (c • u))) = _; rw [smul_comm, h, map_smul]; rfl },
           fun _ => rfl, fun u => hAmem 0 _⟩,
          fun u => by dsimp only; rw [(hRow A hA 0 _).2.2, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ h21, one_smul]⟩
    obtain ⟨f, hf_lin, hf2⟩ := hex_f
    obtain ⟨Φ, hΦ⟩ := span_col_basis_row_maps_w64 hdim3 f hf_lin 2 hf2
    have hE0 : ∀ b₀ b₁ : Fin 3 → K, T_rem E01 (rowsB3W64 b₀ b₁) = 0 := fun b₀ b₁ => by
      have h2_0 : (T_rem E01 (rowsB3W64 b₀ b₁)) 2 = 0 := by rw [(hRow E01 hE01 b₀ b₁).2.2]; simp [E01]
      ext r c
      have hr := hΦ (T_rem E01 (rowsB3W64 b₀ b₁)) (hEmem b₀ b₁) r
      rw [h2_0, map_zero] at hr; rw [hr]; rfl
    obtain ⟨b₀, b₁, hne⟩ := h_P1 E01 hE01
      (fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simpa [E01] using congrFun (congrFun hz 0) 1))
      (Pi.single 0 1) (fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun hz 0))
    exact hne (by rw [hE0 b₀ b₁, Matrix.zero_mulVec])
  have h_P3 : 4 ≤ finrank K (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) =>
      T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))) := by
    by_contra! hle3
    exact h_row2_kill (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) =>
      T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))) (Nat.lt_succ_iff.mp hle3) E20 (Submodule.subset_span (by simp)) (Or.inl (by simp [E20]))
      (fun b₀ b₁ => Submodule.subset_span ⟨(⟨E20, Submodule.subset_span (by simp)⟩, b₀, b₁), rfl⟩)
      (Submodule.subset_span (by simp)) (fun b₀ b₁ => Submodule.subset_span ⟨(⟨E01, Submodule.subset_span (by simp)⟩, b₀, b₁), rfl⟩)
  have h_P4 : ∀ A₁ A₂ : A_c, LinearIndependent K ![A₁, A₂] →
      (∃ b₀ b₁ : Fin 3 → K, (b₀ ≠ 0 ∨ b₁ ≠ 0) ∧ T_rem A₁.1 (rowsB3W64 b₀ b₁) = 0 ∧ T_rem A₂.1 (rowsB3W64 b₀ b₁) = 0) →
      4 ≤ finrank K (Submodule.span K (Set.range (fun p : ((K × K) × (Fin 3 → K) × (Fin 3 → K)) =>
        T_rem (p.1.1 • A₁.1 + p.1.2 • A₂.1) (rowsB3W64 p.2.1 p.2.2)))) := by
    intro A₁ A₂ hli ⟨b₀, b₁, hbnz, hkill1, hkill2⟩
    by_contra! hle3
    let S_H := Submodule.span K (Set.range (fun p : ((K × K) × (Fin 3 → K) × (Fin 3 → K)) =>
      T_rem (p.1.1 • A₁.1 + p.1.2 • A₂.1) (rowsB3W64 p.2.1 p.2.2)))
    let H_sub := Submodule.span K ({A₁, A₂} : Set A_c)
    have hH2 : finrank K H_sub = 2 := by
      have hset : ({A₁, A₂} : Set A_c) = Set.range ![A₁, A₂] := by
        ext x; constructor
        · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp
      have hHeq : H_sub = Submodule.span K (Set.range ![A₁, A₂]) := by rw [← hset]
      rw [hHeq, finrank_span_eq_card hli, Fintype.card_fin]
    let row2_map : H_sub →ₗ[K] (Fin 2 → K) :=
      { toFun := fun A k => if k = 0 then A.1.1 2 0 else A.1.1 2 1
        map_add' := fun _ _ => by ext k; fin_cases k <;> simp, map_smul' := fun _ _ => by ext k; fin_cases k <;> simp }
    by_cases hsurj : Function.Surjective row2_map
    · obtain ⟨C₀, hC₀⟩ := hsurj ![1, 0]; obtain ⟨C₁, hC₁⟩ := hsurj ![0, 1]
      have hk : ∀ A ∈ H_sub, A.1 2 0 • b₀ + A.1 2 1 • b₁ = 0 := fun A hA => by
        obtain ⟨c₁, B', hB', rfl⟩ := Submodule.mem_span_insert.mp hA; obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hB'
        have hT : T_rem (c₁ • A₁.1 + c₂ • A₂.1) (rowsB3W64 b₀ b₁) = 0 := by
          rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            hkill1, hkill2, smul_zero, smul_zero, add_zero]
        have h2 := congrFun hT 2
        change (T_rem (c₁ • A₁.1 + c₂ • A₂.1) (rowsB3W64 b₀ b₁)) 2 = 0 at h2
        rwa [(hRow _ (Submodule.add_mem _ (Submodule.smul_mem _ _ A₁.2) (Submodule.smul_mem _ _ A₂.2)) b₀ b₁).2.2] at h2
      have hb0 : b₀ = 0 := by
        have h := hk C₀.1 C₀.2
        have h0 := congrFun hC₀ 0; have h1 := congrFun hC₀ 1; simp [row2_map] at h0 h1
        simpa [h0, h1] using h
      have hb1 : b₁ = 0 := by
        have h := hk C₁.1 C₁.2
        have h0 := congrFun hC₁ 0; have h1 := congrFun hC₁ 1; simp [row2_map] at h0 h1
        simpa [h0, h1] using h
      rcases hbnz with h0 | h1 <;> [exact h0 hb0; exact h1 hb1]
    · have hker_ne : row2_map.ker ≠ ⊥ := row2_exit_w64 K H_sub row2_map hH2 hsurj
      obtain ⟨C_z, hCz_ker, hCz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have h20 : C_z.1.1 2 0 = 0 := by simpa [row2_map] using congrFun (LinearMap.mem_ker.mp hCz_ker) 0
      have h21 : C_z.1.1 2 1 = 0 := by simpa [row2_map] using congrFun (LinearMap.mem_ker.mp hCz_ker) 1
      have h01 : C_z.1.1 0 1 ≠ 0 := fun h0 => hCz_ne (Subtype.ext (Subtype.ext (by
        have ⟨hc0, hc10, hc11⟩ := hA_col C_z.1.1 C_z.1.2
        have hA2 : ∀ r, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
        ext r c; fin_cases r <;> fin_cases c <;> simp [hc0, hc10, hc11, h20, h21, h0, hA2 0, hA2 1, hA2 2])))
      have hE01_mem : E01 ∈ (H_sub.map A_c.subtype) := by
        have hEq : C_z.1.1 = (C_z.1.1 0 1) • E01 := by
          have ⟨hc0, hc10, hc11⟩ := hA_col C_z.1.1 C_z.1.2
          have hA2 : ∀ r, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
          ext r c; fin_cases r <;> fin_cases c <;> simp [hc0, hc10, hc11, h20, h21, hA2 0, hA2 1, hA2 2, E01]
        have hm := H_sub.smul_mem (C_z.1.1 0 1)⁻¹ C_z.2
        refine ⟨((C_z.1.1 0 1)⁻¹ • C_z.1), hm, ?_⟩
        calc (A_c.subtype ((C_z.1.1 0 1)⁻¹ • C_z.1)) = (C_z.1.1 0 1)⁻¹ • C_z.1.1 := rfl
          _ = (C_z.1.1 0 1)⁻¹ • (C_z.1.1 0 1 • E01) := congrArg _ hEq
          _ = E01 := by rw [smul_smul, inv_mul_cancel₀ h01, one_smul]
      obtain ⟨A_r, hAr2⟩ : ∃ A_r : H_sub, A_r.1.1 2 0 ≠ 0 ∨ A_r.1.1 2 1 ≠ 0 := by
        by_contra! h0
        have hle1 : H_sub ≤ Submodule.span K {C_z.1} := fun A hA => by
          have hA20 : A.1 2 0 = 0 := (h0 ⟨A, hA⟩).1; have hA21 : A.1 2 1 = 0 := (h0 ⟨A, hA⟩).2
          rw [Submodule.mem_span_singleton]; refine ⟨(C_z.1.1 0 1)⁻¹ * A.1 0 1, Subtype.ext ?_⟩
          have ⟨hc0, hc10, hc11⟩ := hA_col A.1 A.2; have ⟨hc0', hc10', hc11'⟩ := hA_col C_z.1.1 C_z.1.2
          have hA2 : ∀ r, A.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A.1 A.2) r
          have hC2 : ∀ r, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [hc0, hc10, hc11, hc0', hc10', hc11', hA20, hA21, h20, h21, hA2 0, hA2 1, hA2 2, hC2 0, hC2 1, hC2 2]
          ring_nf; rw [mul_inv_cancel₀ h01, one_mul]
        have hd := (Submodule.finrank_mono hle1).trans (finrank_span_singleton (show C_z.1 ≠ 0 from fun h => hCz_ne (Subtype.ext h))).le
        omega
      have hSH_mem : ∀ A ∈ (H_sub.map A_c.subtype), ∀ u₀ u₁, T_rem A (rowsB3W64 u₀ u₁) ∈ S_H := fun A ⟨A', hA', hEq⟩ u₀ u₁ => by
        subst hEq; obtain ⟨c₁, B', hB', rfl⟩ := Submodule.mem_span_insert.mp hA'
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hB'
        exact Submodule.subset_span ⟨((c₁, c₂), (u₀, u₁)), rfl⟩
      exact h_row2_kill S_H (Nat.lt_succ_iff.mp hle3) A_r.1.1 A_r.1.2 hAr2
        (fun u₀ u₁ => hSH_mem A_r.1.1 ⟨A_r.1, A_r.2, rfl⟩ u₀ u₁)
        (Submodule.subset_span (by simp)) (fun u₀ u₁ => hSH_mem E01 hE01_mem u₀ u₁)
  exact rref_trichotomy_close_w64 hJ12 A_c hAc3 U_J b_J W_J v_J hv_nz hker3 hU_inj hrel_Ac hBe2
    T_rem h_Trem_eq h_P1 h_all2 h_P2_two3 h_P3 h_P4

/-- Arbitrary-`[Field K]` elimination of `Group B` (`S1+A2_2c`: `sDir = [e₀,e₁,e₀+e₁]`, `aDir = [e₀,e₀,e₁]`). -/
theorem thm59_5_group_b_2c_exclusion_w64 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (G : Set I) (hG9 : G.ncard = 9)
    (G_part : Fin 3 → Set I) (hGp_sub : ∀ k, G_part k ⊆ G)
    (hGp_disj : Pairwise (fun k₁ k₂ => Disjoint (G_part k₁) (G_part k₂)))
    (hGp_card : ∀ k, (G_part k).ncard = 3)
    (hU_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ y : Fin 3 → K,
      alg.U i = vecMulVec (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k) y)
    (hV_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ w : Fin 3 → K,
      alg.V i = vecMulVec w (![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1] k)) : False := by
  let aDir : Fin 3 → (Fin 3 → K) := ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]
  let E10 : Matrix (Fin 3) (Fin 3) K := Matrix.single 1 0 1
  let E20 : Matrix (Fin 3) (Fin 3) K := Matrix.single 2 0 1
  let E21 : Matrix (Fin 3) (Fin 3) K := Matrix.single 2 1 1
  let A_c : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {E10, E20, E21}
  have hAc3 : finrank K A_c = 3 := span_three_single_finrank_w64 (1, 0) (2, 0) (2, 1) (by decide) (by decide) (by decide)
  have hAc_A0 : ∀ A ∈ A_c, A *ᵥ Pi.single 2 (1 : K) = 0 := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> ext r <;> fin_cases r <;> simp [E10, E20, E21, Matrix.mulVec, dotProduct, Matrix.single_apply, Fin.sum_univ_three]
    | zero => ext r; simp
    | add _ _ _ _ ih1 ih2 => rw [Matrix.add_mulVec, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [Matrix.smul_mulVec, ih, smul_zero]
  have hAc_disj : A_c ⊓ Submodule.span K (Set.range fun k : Fin 3 =>
      vecMulVec (aDir k) (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k)) = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨hMc, hMp⟩
    have hc : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 1 1 = 0 := by
      clear hMp; induction hMc using Submodule.span_induction with
      | mem x hx => rcases hx with rfl | rfl | rfl <;> simp [E10, E20, E21]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
      | smul s _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
    have h02 : ∀ r, M r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 M hMc) r
    have h_eq : M 1 0 = M 1 1 ∧ M 2 0 = 0 ∧ M 2 1 = 0 := by
      clear hMc h02 hc; induction hMp using Submodule.span_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; fin_cases k <;> simp [aDir, vecMulVec, Pi.single_apply]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
      | smul s _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
    exact (Submodule.mem_bot K).mpr (Matrix.ext fun r c => by
      fin_cases r <;> fin_cases c <;>
        simp [hc.1, hc.2.1, hc.2.2, h_eq.1, h_eq.2.1, h_eq.2.2, h02 0, h02 1, h02 2])
  obtain ⟨U_J, b_J, W_J, v_J, G_op, T_rem, hJ12, hv_nz, hker3, hU_inj, hrel_Ac, hBe2,
    h_Trem_eq, h_Trem_rows, hG_vec2⟩ := thm59_5_shared_bridge_w64 alg hl G hG9 G_part hGp_sub hGp_disj hGp_card
    aDir hU_vec hV_vec A_c hAc_A0 hAc_disj
  have hG_row0 : ∀ k A v r, aDir k r = 0 → (G_op k A v) r = 0 := fun k A v r hr => by
    obtain ⟨vec, hv⟩ := hG_vec2 k A v; rw [hv r, hr, zero_smul]
  have hA_col : ∀ A ∈ A_c, A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 1 = 0 := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> simp [E10, E20, E21]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
    | smul c _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
  have hRow : ∀ A ∈ A_c, ∀ b₀ b₁ : Fin 3 → K,
      (T_rem A (rowsB3W64 b₀ b₁)) 0 = -(G_op 0 A b₀) 0 - (G_op 1 A b₁) 0 ∧
      (T_rem A (rowsB3W64 b₀ b₁)) 1 = A 1 0 • b₀ - (G_op 2 A (b₀ + b₁)) 1 ∧
      (T_rem A (rowsB3W64 b₀ b₁)) 2 = A 2 0 • b₀ + A 2 1 • b₁ := fun A hA b₀ b₁ => by
    have ⟨hc00, hc01, hc11⟩ := hA_col A hA; have hr := h_Trem_rows A b₀ b₁
    have hg01 : (G_op 0 A b₀) 1 = 0 := hG_row0 0 A b₀ 1 (by simp [aDir])
    have hg02 : (G_op 0 A b₀) 2 = 0 := hG_row0 0 A b₀ 2 (by simp [aDir])
    have hg11 : (G_op 1 A b₁) 1 = 0 := hG_row0 1 A b₁ 1 (by simp [aDir])
    have hg12 : (G_op 1 A b₁) 2 = 0 := hG_row0 1 A b₁ 2 (by simp [aDir])
    have hg20 : (G_op 2 A (b₀ + b₁)) 0 = 0 := hG_row0 2 A (b₀ + b₁) 0 (by simp [aDir])
    have hg22 : (G_op 2 A (b₀ + b₁)) 2 = 0 := hG_row0 2 A (b₀ + b₁) 2 (by simp [aDir])
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun hr 0
      change (T_rem A (rowsB3W64 b₀ b₁)) 0 = (A * rowsB3W64 b₀ b₁) 0 - ((G_op 0 A) b₀) 0 - ((G_op 1 A) b₁) 0 - ((G_op 2 A) (b₀ + b₁)) 0 at h0
      rw [row_of_mul_rowsB3_w64, hc00, hc01, hg20, zero_smul, zero_smul, add_zero, sub_zero, zero_sub] at h0; exact h0
    · have h1 := congrFun hr 1
      change (T_rem A (rowsB3W64 b₀ b₁)) 1 = (A * rowsB3W64 b₀ b₁) 1 - ((G_op 0 A) b₀) 1 - ((G_op 1 A) b₁) 1 - ((G_op 2 A) (b₀ + b₁)) 1 at h1
      rw [row_of_mul_rowsB3_w64, hc11, hg01, hg11, zero_smul, add_zero, sub_zero, sub_zero] at h1; exact h1
    · have h2 := congrFun hr 2
      change (T_rem A (rowsB3W64 b₀ b₁)) 2 = (A * rowsB3W64 b₀ b₁) 2 - ((G_op 0 A) b₀) 2 - ((G_op 1 A) b₁) 2 - ((G_op 2 A) (b₀ + b₁)) 2 at h2
      rw [row_of_mul_rowsB3_w64, hg02, hg12, hg22, sub_zero, sub_zero, sub_zero] at h2; exact h2
  have h_P1 : ∀ A ∈ A_c, A ≠ 0 → ∀ w ≠ 0, ∃ b₀ b₁ : Fin 3 → K, T_rem A (rowsB3W64 b₀ b₁) *ᵥ w ≠ 0 := by
    intro A hA hAne w hw; by_contra! hkill
    have hkill_r : ∀ b₀ b₁ r, (T_rem A (rowsB3W64 b₀ b₁)) r ⬝ᵥ w = 0 := fun b₀ b₁ r => congrFun (hkill b₀ b₁) r
    have h20 : A 2 0 = 0 := by
      obtain ⟨b₀, hb₀⟩ := exists_dotProduct_eq_one w hw
      have h2 := hkill_r b₀ 0 2; rw [(hRow A hA b₀ 0).2.2, smul_zero, add_zero, smul_dotProduct, smul_eq_mul, hb₀, mul_one] at h2; exact h2
    have h21 : A 2 1 = 0 := by
      obtain ⟨b₁, hb₁⟩ := exists_dotProduct_eq_one w hw
      have h2 := hkill_r 0 b₁ 2; rw [(hRow A hA 0 b₁).2.2, smul_zero, zero_add, smul_dotProduct, smul_eq_mul, hb₁, mul_one] at h2; exact h2
    have h10 : A 1 0 ≠ 0 := fun hx => hAne (Matrix.ext fun r c => by
      have ⟨hc00, hc01, hc11⟩ := hA_col A hA
      have hA2 : ∀ r, A r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A hA) r
      fin_cases r <;> fin_cases c <;> simp [hc00, hc01, hc11, h20, h21, hx, hA2 0, hA2 1, hA2 2])
    obtain ⟨b₀, hb₀⟩ := exists_dotProduct_eq_one w hw
    have mat_row0 : ((0 : Matrix (Fin 3) (Fin 3) K) 1) = 0 := rfl
    have h1 := hkill_r b₀ (-b₀) 1
    rw [(hRow A hA b₀ (-b₀)).2.1, add_neg_cancel, map_zero, mat_row0, sub_zero,
      smul_dotProduct, smul_eq_mul, hb₀, mul_one] at h1
    exact h10 h1
  have h_all3 : ∀ A ∈ A_c, A ≠ 0 →
      3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))) := by
    intro A hA hAne
    let S_A := Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))
    by_cases h20 : A 2 0 ≠ 0
    · exact span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0))
        (fun u => Submodule.subset_span ⟨((A 2 0)⁻¹ • u, 0), rfl⟩) 2
        (fun u => by rw [(hRow A hA _ 0).2.2, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h20, one_smul])
    · by_cases h21 : A 2 1 ≠ 0
      · exact span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)))
          (fun u => Submodule.subset_span ⟨(0, (A 2 1)⁻¹ • u), rfl⟩) 2
          (fun u => by rw [(hRow A hA 0 _).2.2, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ h21, one_smul])
      · push Not at h20 h21
        have h10 : A 1 0 ≠ 0 := fun hx => hAne (Matrix.ext fun r c => by
          have ⟨hc00, hc01, hc11⟩ := hA_col A hA
          have hA2 : ∀ r, A r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A hA) r
          fin_cases r <;> fin_cases c <;> simp [hc00, hc01, hc11, h20, h21, hx, hA2 0, hA2 1, hA2 2])
        have mat_row0 : ((0 : Matrix (Fin 3) (Fin 3) K) 1) = 0 := rfl
        exact span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 ((A 1 0)⁻¹ • u) (-((A 1 0)⁻¹ • u))))
          (fun u => Submodule.subset_span ⟨((A 1 0)⁻¹ • u, -((A 1 0)⁻¹ • u)), rfl⟩) 1
          (fun u => by rw [(hRow A hA _ _).2.1, add_neg_cancel, map_zero, mat_row0, sub_zero, smul_smul, mul_inv_cancel₀ h10, one_smul])
  have h_row2_kill : ∀ (S_H : Submodule K (Matrix (Fin 3) (Fin 3) K)), finrank K S_H ≤ 3 →
      ∀ A ∈ A_c, (A 2 0 ≠ 0 ∨ A 2 1 ≠ 0) → (∀ b₀ b₁, T_rem A (rowsB3W64 b₀ b₁) ∈ S_H) →
      E10 ∈ A_c → (∀ b₀ b₁, T_rem E10 (rowsB3W64 b₀ b₁) ∈ S_H) → False := by
    intro S_H hdim3 A hA h2 hAmem hE10 hEmem
    have hex_f : ∃ f : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) K,
        (∃ L : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K, (∀ u, L u = f u) ∧ ∀ u, f u ∈ S_H) ∧
        ∀ u, (f u) 2 = u := by
      rcases h2 with h20 | h21
      · refine ⟨fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0),
          ⟨{ toFun := fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) 0),
             map_add' := fun u₁ u₂ => by
               have h := rowsB3_add_w64 ((A 2 0)⁻¹ • u₁) 0 ((A 2 0)⁻¹ • u₂) (0 : Fin 3 → K); rw [add_zero] at h
               change T_rem A (rowsB3W64 ((A 2 0)⁻¹ • (u₁ + u₂)) 0) = _; rw [smul_add, h, map_add]
             map_smul' := fun c u => by
               have h := rowsB3_smul_w64 c ((A 2 0)⁻¹ • u) (0 : Fin 3 → K); rw [smul_zero] at h
               change T_rem A (rowsB3W64 ((A 2 0)⁻¹ • (c • u)) 0) = _; rw [smul_comm, h, map_smul]; rfl },
           fun _ => rfl, fun u => hAmem _ 0⟩,
          fun u => by dsimp only; rw [(hRow A hA _ 0).2.2, smul_zero, add_zero, smul_smul, mul_inv_cancel₀ h20, one_smul]⟩
      · refine ⟨fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)),
          ⟨{ toFun := fun u => T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • u)),
             map_add' := fun u₁ u₂ => by
               have h := rowsB3_add_w64 (0 : Fin 3 → K) ((A 2 1)⁻¹ • u₁) 0 ((A 2 1)⁻¹ • u₂); rw [zero_add] at h
               change T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • (u₁ + u₂))) = _; rw [smul_add, h, map_add]
             map_smul' := fun c u => by
               have h := rowsB3_smul_w64 c (0 : Fin 3 → K) ((A 2 1)⁻¹ • u); rw [smul_zero] at h
               change T_rem A (rowsB3W64 0 ((A 2 1)⁻¹ • (c • u))) = _; rw [smul_comm, h, map_smul]; rfl },
           fun _ => rfl, fun u => hAmem 0 _⟩,
          fun u => by dsimp only; rw [(hRow A hA 0 _).2.2, smul_zero, zero_add, smul_smul, mul_inv_cancel₀ h21, one_smul]⟩
    obtain ⟨f, hf_lin, hf2⟩ := hex_f
    obtain ⟨Φ, hΦ⟩ := span_col_basis_row_maps_w64 hdim3 f hf_lin 2 hf2
    have h1_0 : ∀ u : Fin 3 → K, u = 0 := fun u => by
      have mat_row0 : ((0 : Matrix (Fin 3) (Fin 3) K) 1) = 0 := rfl
      have hm := hΦ (T_rem E10 (rowsB3W64 u (-u))) (hEmem u (-u)) 1
      have h2_0 : (T_rem E10 (rowsB3W64 u (-u))) 2 = 0 := by rw [(hRow E10 hE10 u (-u)).2.2]; simp [E10]
      have h1_eq : (T_rem E10 (rowsB3W64 u (-u))) 1 = u := by
        rw [(hRow E10 hE10 u (-u)).2.1, add_neg_cancel, map_zero, mat_row0, sub_zero]; simp [E10]
      rw [h1_eq, h2_0, map_zero] at hm; exact hm
    exact one_ne_zero (congrFun (h1_0 (Pi.single 0 1)) 0)
  have h_P3 : 4 ≤ finrank K (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) =>
      T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))) := by
    by_contra! hle3
    exact h_row2_kill (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) =>
      T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))) (Nat.lt_succ_iff.mp hle3) E20 (Submodule.subset_span (by simp)) (Or.inl (by simp [E20]))
      (fun b₀ b₁ => Submodule.subset_span ⟨(⟨E20, Submodule.subset_span (by simp)⟩, b₀, b₁), rfl⟩)
      (Submodule.subset_span (by simp)) (fun b₀ b₁ => Submodule.subset_span ⟨(⟨E10, Submodule.subset_span (by simp)⟩, b₀, b₁), rfl⟩)
  have h_P4 : ∀ A₁ A₂ : A_c, LinearIndependent K ![A₁, A₂] →
      (∃ b₀ b₁ : Fin 3 → K, (b₀ ≠ 0 ∨ b₁ ≠ 0) ∧ T_rem A₁.1 (rowsB3W64 b₀ b₁) = 0 ∧ T_rem A₂.1 (rowsB3W64 b₀ b₁) = 0) →
      4 ≤ finrank K (Submodule.span K (Set.range (fun p : ((K × K) × (Fin 3 → K) × (Fin 3 → K)) =>
        T_rem (p.1.1 • A₁.1 + p.1.2 • A₂.1) (rowsB3W64 p.2.1 p.2.2)))) := by
    intro A₁ A₂ hli ⟨b₀, b₁, hbnz, hkill1, hkill2⟩
    by_contra! hle3
    let S_H := Submodule.span K (Set.range (fun p : ((K × K) × (Fin 3 → K) × (Fin 3 → K)) =>
      T_rem (p.1.1 • A₁.1 + p.1.2 • A₂.1) (rowsB3W64 p.2.1 p.2.2)))
    let H_sub := Submodule.span K ({A₁, A₂} : Set A_c)
    have hH2 : finrank K H_sub = 2 := by
      have hset : ({A₁, A₂} : Set A_c) = Set.range ![A₁, A₂] := by
        ext x; constructor
        · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
        · rintro ⟨k, rfl⟩; fin_cases k <;> simp
      have hHeq : H_sub = Submodule.span K (Set.range ![A₁, A₂]) := by rw [← hset]
      rw [hHeq, finrank_span_eq_card hli, Fintype.card_fin]
    let row2_map : H_sub →ₗ[K] (Fin 2 → K) :=
      { toFun := fun A k => if k = 0 then A.1.1 2 0 else A.1.1 2 1
        map_add' := fun _ _ => by ext k; fin_cases k <;> simp, map_smul' := fun _ _ => by ext k; fin_cases k <;> simp }
    by_cases hsurj : Function.Surjective row2_map
    · obtain ⟨C₀, hC₀⟩ := hsurj ![1, 0]; obtain ⟨C₁, hC₁⟩ := hsurj ![0, 1]
      have hk : ∀ A ∈ H_sub, A.1 2 0 • b₀ + A.1 2 1 • b₁ = 0 := fun A hA => by
        obtain ⟨c₁, B', hB', rfl⟩ := Submodule.mem_span_insert.mp hA; obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hB'
        have hT : T_rem (c₁ • A₁.1 + c₂ • A₂.1) (rowsB3W64 b₀ b₁) = 0 := by
          rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            hkill1, hkill2, smul_zero, smul_zero, add_zero]
        have h2 := congrFun hT 2
        change (T_rem (c₁ • A₁.1 + c₂ • A₂.1) (rowsB3W64 b₀ b₁)) 2 = 0 at h2
        rwa [(hRow _ (Submodule.add_mem _ (Submodule.smul_mem _ _ A₁.2) (Submodule.smul_mem _ _ A₂.2)) b₀ b₁).2.2] at h2
      have hb0 : b₀ = 0 := by
        have h := hk C₀.1 C₀.2
        have h0 := congrFun hC₀ 0; have h1 := congrFun hC₀ 1; simp [row2_map] at h0 h1
        simpa [h0, h1] using h
      have hb1 : b₁ = 0 := by
        have h := hk C₁.1 C₁.2
        have h0 := congrFun hC₁ 0; have h1 := congrFun hC₁ 1; simp [row2_map] at h0 h1
        simpa [h0, h1] using h
      rcases hbnz with h0 | h1 <;> [exact h0 hb0; exact h1 hb1]
    · have hker_ne : row2_map.ker ≠ ⊥ := row2_exit_w64 K H_sub row2_map hH2 hsurj
      obtain ⟨C_z, hCz_ker, hCz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have h20 : C_z.1.1 2 0 = 0 := by simpa [row2_map] using congrFun (LinearMap.mem_ker.mp hCz_ker) 0
      have h21 : C_z.1.1 2 1 = 0 := by simpa [row2_map] using congrFun (LinearMap.mem_ker.mp hCz_ker) 1
      have h10 : C_z.1.1 1 0 ≠ 0 := fun h0 => hCz_ne (Subtype.ext (Subtype.ext (by
        have ⟨hc00, hc01, hc11⟩ := hA_col C_z.1.1 C_z.1.2
        have hA2 : ∀ r, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
        ext r c; fin_cases r <;> fin_cases c <;> simp [hc00, hc01, hc11, h20, h21, h0, hA2 0, hA2 1, hA2 2])))
      have hE10_mem : E10 ∈ (H_sub.map A_c.subtype) := by
        have hEq : C_z.1.1 = (C_z.1.1 1 0) • E10 := by
          have ⟨hc00, hc01, hc11⟩ := hA_col C_z.1.1 C_z.1.2
          have hA2 : ∀ r, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
          ext r c; fin_cases r <;> fin_cases c <;> simp [hc00, hc01, hc11, h20, h21, hA2 0, hA2 1, hA2 2, E10]
        refine ⟨((C_z.1.1 1 0)⁻¹ • C_z.1), H_sub.smul_mem (C_z.1.1 1 0)⁻¹ C_z.2, ?_⟩
        calc (A_c.subtype ((C_z.1.1 1 0)⁻¹ • C_z.1)) = (C_z.1.1 1 0)⁻¹ • C_z.1.1 := rfl
          _ = (C_z.1.1 1 0)⁻¹ • (C_z.1.1 1 0 • E10) := congrArg _ hEq
          _ = E10 := by rw [smul_smul, inv_mul_cancel₀ h10, one_smul]
      obtain ⟨A_r, hAr2⟩ : ∃ A_r : H_sub, A_r.1.1 2 0 ≠ 0 ∨ A_r.1.1 2 1 ≠ 0 := by
        by_contra! h0
        have hle1 : H_sub ≤ Submodule.span K {C_z.1} := fun A hA => by
          have hA20 : A.1 2 0 = 0 := (h0 ⟨A, hA⟩).1; have hA21 : A.1 2 1 = 0 := (h0 ⟨A, hA⟩).2
          rw [Submodule.mem_span_singleton]; refine ⟨(C_z.1.1 1 0)⁻¹ * A.1 1 0, Subtype.ext ?_⟩
          have ⟨hc00, hc01, hc11⟩ := hA_col A.1 A.2; have ⟨hc00', hc01', hc11'⟩ := hA_col C_z.1.1 C_z.1.2
          have hA2 : ∀ r, A.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A.1 A.2) r
          have hC2 : ∀ r, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [hc00, hc01, hc11, hc00', hc01', hc11', hA20, hA21, h20, h21, hA2 0, hA2 1, hA2 2, hC2 0, hC2 1, hC2 2]
          ring_nf; rw [mul_inv_cancel₀ h10, one_mul]
        have hd := (Submodule.finrank_mono hle1).trans (finrank_span_singleton (show C_z.1 ≠ 0 from fun h => hCz_ne (Subtype.ext h))).le
        omega
      have hSH_mem : ∀ A ∈ (H_sub.map A_c.subtype), ∀ u₀ u₁, T_rem A (rowsB3W64 u₀ u₁) ∈ S_H := fun A ⟨A', hA', hEq⟩ u₀ u₁ => by
        subst hEq; obtain ⟨c₁, B', hB', rfl⟩ := Submodule.mem_span_insert.mp hA'
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hB'
        exact Submodule.subset_span ⟨((c₁, c₂), (u₀, u₁)), rfl⟩
      exact h_row2_kill S_H (Nat.lt_succ_iff.mp hle3) A_r.1.1 A_r.1.2 hAr2
        (fun u₀ u₁ => hSH_mem A_r.1.1 ⟨A_r.1, A_r.2, rfl⟩ u₀ u₁)
        (Submodule.subset_span (by simp)) (fun u₀ u₁ => hSH_mem E10 hE10_mem u₀ u₁)
  exact rref_trichotomy_close_w64 hJ12 A_c hAc3 U_J b_J W_J v_J hv_nz hker3 hU_inj hrel_Ac hBe2
    T_rem h_Trem_eq h_P1 (fun A hA hAne => (h_all3 A hA hAne).trans' (by decide))
    (fun A_b hAb_li =>
      have hne : ∀ p : Fin 3, (A_b p).1 ≠ 0 := fun p h0 =>
        have hAp0 : A_b p = 0 := Subtype.ext h0
        have hsum0 : (∑ x : Fin 3, (if x = p then (1 : K) else 0) • A_b x) = 0 := by
          rw [Finset.sum_eq_single p]; simp [hAp0]; intro q _ hqp; simp [hqp]; intro hm; exact False.elim (hm (Finset.mem_univ p))
        (one_ne_zero : (1 : K) ≠ 0) (by simpa using (Fintype.linearIndependent_iff.mp hAb_li (fun x => if x = p then (1 : K) else 0) hsum0 p).symm)
      ⟨0, 1, by decide, h_all3 _ (A_b 0).2 (hne 0), h_all3 _ (A_b 1).2 (hne 1)⟩)
    h_P3 h_P4

end GroupBExclusionsW64
end MMRank.ExactAlgorithm
