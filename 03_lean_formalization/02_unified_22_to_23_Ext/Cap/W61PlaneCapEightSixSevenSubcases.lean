import Cap.W60PlaneCapEightAndDoublePlaneExclusion

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

private def evalMulVecW61 {K : Type uK} [Field K] (zStar : Fin 3 → K) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) where
  toFun b := b *ᵥ zStar
  map_add' b₁ b₂ := Matrix.add_mulVec b₁ b₂ zStar
  map_smul' r b := Matrix.smul_mulVec r b zStar

section PureRowAndSevenPureShort

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `(3, 4)` / `(4, 3)` partition for `7` visible labels split across two
    physical first-factor rows (`row_class_card_le_four_at_twenty_one`). -/
theorem eight_plane_pure_row_partition_three_four
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (R I₀ I₁ : Set I) (hR7 : R.ncard = 7) (huni : R = I₀ ∪ I₁) (hdisj : Disjoint I₀ I₁)
    (x₀ x₁ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0)
    (hI₀_row : ∀ i ∈ I₀, alg.U i ∈ matricesInto (S := Fin 3) (Submodule.span K {x₀}))
    (hI₁_row : ∀ i ∈ I₁, alg.U i ∈ matricesInto (S := Fin 3) (Submodule.span K {x₁})) :
    (I₀.ncard = 3 ∧ I₁.ncard = 4) ∨ (I₀.ncard = 4 ∧ I₁.ncard = 3) := by
  have h0 : I₀.ncard ≤ 4 := alg.row_class_card_le_four_at_twenty_one rfl rfl rfl hl x₀ hx₀ I₀ hI₀_row
  have h1 : I₁.ncard ≤ 4 := alg.row_class_card_le_four_at_twenty_one rfl rfl rfl hl x₁ hx₁ I₁ hI₁_row
  have hsum : R.ncard = I₀.ncard + I₁.ncard := by
    rw [huni, Set.ncard_union_eq hdisj (Set.toFinite I₀) (Set.toFinite I₁)]
  omega

/-- Arbitrary-`[Field K]` `(4, 4)` partition when all `8` labels of a physical plane split across
    two physical first-factor rows (`eight_plane_pure_rows_exclusion.md` line 7). -/
theorem eight_plane_pure_rows_four_four
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (G I₀ I₁ : Set I) (hG8 : G.ncard = 8) (huni : G = I₀ ∪ I₁) (hdisj : Disjoint I₀ I₁)
    (x₀ x₁ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0)
    (hI₀_row : ∀ i ∈ I₀, alg.U i ∈ matricesInto (S := Fin 3) (Submodule.span K {x₀}))
    (hI₁_row : ∀ i ∈ I₁, alg.U i ∈ matricesInto (S := Fin 3) (Submodule.span K {x₁})) :
    I₀.ncard = 4 ∧ I₁.ncard = 4 := by
  have h0 : I₀.ncard ≤ 4 := alg.row_class_card_le_four_at_twenty_one rfl rfl rfl hl x₀ hx₀ I₀ hI₀_row
  have h1 : I₁.ncard ≤ 4 := alg.row_class_card_le_four_at_twenty_one rfl rfl rfl hl x₁ hx₁ I₁ hI₁_row
  have hsum : G.ncard = I₀.ncard + I₁.ncard := by
    rw [huni, Set.ncard_union_eq hdisj (Set.toFinite I₀) (Set.toFinite I₁)]
  omega

/-- Arbitrary-`[Field K]` `eight_plane_seven_pure_short.md` final contradiction:
    two linearly independent row-0 tests `φ₁, φ₂ ∈ coordinateHyperplane z₀` (`f₀ ⬝ᵥ z₀ = 1`)
    satisfying `W ⊗ K φ_k ≤ B_k ⊔ D₀` (`W = coordinateHyperplane h₀`, `finrank B_k = 2`,
    `D₀ = matricesInto (span {f₀})`) and `vecMulVec y₀ (φ_k) ∈ B_k ⊔ D₀ ⊔ span {b_*}`
    (`h₀ ⬝ᵥ y₀ = 1`) must both lie in `coordinateHyperplane z₀ ⊓ span {f₀, h₀ ᵥ* b_*}` (`dim ≤ 1`),
    contradicting linear independence (`2 ≤ 1`, `False`)! -/
theorem eight_plane_seven_pure_row_contradiction
    (z₀ f₀ : Fin 3 → K) (hf₀z₀ : f₀ ⬝ᵥ z₀ = 1)
    (h₀ y₀ : Fin 3 → K) (hh₀ : h₀ ≠ 0) (hh₀y₀ : h₀ ⬝ᵥ y₀ = 1)
    (bStar : Matrix (Fin 3) (Fin 3) K)
    (φ : Fin 2 → Fin 3 → K) (hφ_li : LinearIndependent K φ)
    (hφ_ann : ∀ k : Fin 2, φ k ∈ coordinateHyperplane z₀)
    (B_sub : Fin 2 → Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hB_dim : ∀ k : Fin 2, finrank K (B_sub k) ≤ 2)
    (hW_sub : ∀ k : Fin 2, ∀ w ∈ coordinateHyperplane h₀,
      vecMulVec w (φ k) ∈ B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f₀}))
    (hfull_sub : ∀ k : Fin 2,
      vecMulVec y₀ (φ k) ∈
        B_sub k ⊔ matricesInto (S := Fin 3) (Submodule.span K {f₀}) ⊔ Submodule.span K {bStar}) :
    False := by
  classical
  let D₀ : Submodule K (Matrix (Fin 3) (Fin 3) K) := matricesInto (S := Fin 3) (Submodule.span K {f₀})
  let W : Submodule K (Fin 3 → K) := coordinateHyperplane h₀
  let evalH : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) := {
    toFun := fun B => h₀ ᵥ* B
    map_add' := fun B₁ B₂ => by ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r B => by ext j; simp [Matrix.vecMul, dotProduct, mul_left_comm, Finset.mul_sum] }
  have hD₀_eval : ∀ d ∈ D₀, evalH d ∈ Submodule.span K {f₀} := by
    intro d hd
    have hd_row : ∀ j : Fin 3, d j ∈ Submodule.span K {f₀} := fun j =>
      (mem_matricesInto _ _).mp hd ⟨Pi.single j 1, by ext k; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
    choose c hc using fun j => Submodule.mem_span_singleton.mp (hd_row j)
    refine Submodule.mem_span_singleton.mpr ⟨∑ j : Fin 3, h₀ j * c j, ?_⟩
    ext s
    simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hdj : d j s = c j * f₀ s := (congrFun (hc j) s).symm
    rw [hdj, mul_assoc]
  have hW_eval : ∀ (k : Fin 2) (w : Fin 3 → K), w ∈ W → evalH (vecMulVec w (φ k)) = 0 := by
    intro k w hw
    ext s
    have hw0 : h₀ ⬝ᵥ w = 0 := hw
    simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, vecMulVec, Matrix.of_apply,
      dotProduct]
    calc ∑ j : Fin 3, h₀ j * (w j * φ k s)
        = (∑ j : Fin 3, h₀ j * w j) * φ k s := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by change (h₀ ⬝ᵥ w) * φ k s = 0; rw [hw0, zero_mul]
  have hB_eval : ∀ (k : Fin 2) (b : Matrix (Fin 3) (Fin 3) K),
      b ∈ B_sub k → evalH b ∈ Submodule.span K {f₀} := by
    intro k b hb
    have hφ_ne : φ k ≠ 0 := hφ_li.ne_zero k
    let mapW : W →ₗ[K] (Matrix (Fin 3) (Fin 3) K ⧸ D₀) := {
      toFun := fun w => D₀.mkQ (vecMulVec w.1 (φ k))
      map_add' := fun w₁ w₂ => by
        rw [← map_add]; congr 1; ext i j; simp [vecMulVec, add_mul]
      map_smul' := fun r w => by
        rw [← map_smul]; congr 1; ext i j; simp [vecMulVec, mul_assoc] }
    have hmapW_inj : Function.Injective mapW := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨w, hw⟩ hker
      rw [LinearMap.mem_ker] at hker
      change D₀.mkQ (vecMulVec w (φ k)) = 0 at hker
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
      by_contra hne0
      have hw_ne : w ≠ 0 := fun h => hne0 (Subtype.ext h)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw_ne
      have hrow : vecMulVec w (φ k) j ∈ Submodule.span K {f₀} :=
        (mem_matricesInto _ _).mp hker ⟨Pi.single j 1, by ext s; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrow
      have hvec : (vecMulVec w (φ k) j) = w j • φ k := by ext s; simp [vecMulVec]
      rw [hvec] at hc
      have hdot1 : (c • f₀) ⬝ᵥ z₀ = c := by rw [smul_dotProduct, smul_eq_mul, hf₀z₀, mul_one]
      have hdot2 : (w j • φ k) ⬝ᵥ z₀ = 0 := by
        have hz : φ k ⬝ᵥ z₀ = 0 := by rw [dotProduct_comm]; exact hφ_ann k
        rw [smul_dotProduct, smul_eq_mul, hz, mul_zero]
      have hc0 : c = 0 := by rw [← hdot1, hc, hdot2]
      rw [hc0, zero_smul] at hc
      exact hφ_ne ((smul_eq_zero.mp hc.symm).resolve_left hj)
    have hW_dim2 : finrank K W = 2 := by
      have hh := finrank_coordinateHyperplane_add_one h₀ hh₀
      change finrank K W + 1 = Fintype.card (Fin 3) at hh
      rw [Fintype.card_fin] at hh; omega
    have hrange_dim : finrank K mapW.range = 2 := by
      rw [LinearMap.finrank_range_of_inj hmapW_inj, hW_dim2]
    have hrange_le : mapW.range ≤ (B_sub k).map D₀.mkQ := by
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      have hmem := hW_sub k w hw
      rw [Submodule.mem_sup] at hmem
      obtain ⟨b', hb', d', hd', hbd⟩ := hmem
      refine ⟨b', hb', ?_⟩
      change D₀.mkQ b' = D₀.mkQ (vecMulVec w (φ k))
      rw [← hbd, map_add]
      simp only [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero D₀).mpr hd', add_zero]
    have hmap_dim : finrank K ((B_sub k).map D₀.mkQ) ≤ 2 :=
      (Submodule.finrank_map_le D₀.mkQ (B_sub k)).trans (hB_dim k)
    have hrange_eq : mapW.range = (B_sub k).map D₀.mkQ := by
      have hle_dim := Submodule.finrank_mono hrange_le
      exact Submodule.eq_of_le_of_finrank_eq hrange_le (by omega)
    have hb_in : D₀.mkQ b ∈ mapW.range := by
      rw [hrange_eq]; exact ⟨b, hb, rfl⟩
    obtain ⟨⟨w, hw⟩, hw_eq⟩ := hb_in
    have hdiff : b - vecMulVec w (φ k) ∈ D₀ := by
      rw [← Submodule.Quotient.mk_eq_zero D₀]
      change D₀.mkQ (b - vecMulVec w (φ k)) = 0
      rw [map_sub]
      change D₀.mkQ b - mapW ⟨w, hw⟩ = 0
      rw [hw_eq, sub_self]
    have hbeq : b = vecMulVec w (φ k) + (b - vecMulVec w (φ k)) := (add_sub_cancel _ b).symm
    rw [hbeq, map_add, hW_eval k w hw, zero_add]
    exact hD₀_eval _ hdiff
  let L_span : Submodule K (Fin 3 → K) := Submodule.span K ({f₀, evalH bStar} : Set (Fin 3 → K))
  have hφ_in_L : ∀ k : Fin 2, φ k ∈ coordinateHyperplane z₀ ⊓ L_span := by
    intro k
    refine ⟨hφ_ann k, ?_⟩
    have hmem := hfull_sub k
    rw [Submodule.mem_sup] at hmem
    obtain ⟨u, hu, bs, hbs, hub⟩ := hmem
    rw [Submodule.mem_sup] at hu
    obtain ⟨b, hb, d, hd, hbd⟩ := hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbs
    have hev : evalH (vecMulVec y₀ (φ k)) = φ k := by
      ext s
      simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, vecMulVec, Matrix.of_apply,
        dotProduct]
      calc ∑ j : Fin 3, h₀ j * (y₀ j * φ k s)
          = (∑ j : Fin 3, h₀ j * y₀ j) * φ k s := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = φ k s := by change (h₀ ⬝ᵥ y₀) * φ k s = φ k s; rw [hh₀y₀, one_mul]
    rw [← hev, ← hub, ← hbd, map_add, map_add, ← hc, map_smul]
    have hf₀_L : f₀ ∈ L_span := Submodule.subset_span (by simp)
    have hbS_L : evalH bStar ∈ L_span := Submodule.subset_span (by simp)
    have hbf : evalH b ∈ L_span :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_L)) (hB_eval k b hb)
    have hdf : evalH d ∈ L_span :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_L)) (hD₀_eval d hd)
    exact L_span.add_mem (L_span.add_mem hbf hdf) (L_span.smul_mem c hbS_L)
  have hL_dim : finrank K L_span ≤ 2 := by
    have hr : Set.range (![f₀, evalH bStar] : Fin 2 → Fin 3 → K) = {f₀, evalH bStar} := by
      ext v; simp [eq_comm, or_comm]
    change finrank K (Submodule.span K ({f₀, evalH bStar} : Set (Fin 3 → K))) ≤ 2
    rw [← hr]
    exact (finrank_range_le_card (R := K) ![f₀, evalH bStar]).trans (by simp)
  have hnot_le : L_span ≠ ⊥ → ¬ L_span ≤ coordinateHyperplane z₀ := by
    intro _ hle
    have hf_ann : f₀ ∈ coordinateHyperplane z₀ := hle (Submodule.subset_span (by simp))
    change z₀ ⬝ᵥ f₀ = 0 at hf_ann
    rw [dotProduct_comm, hf₀z₀] at hf_ann
    exact one_ne_zero hf_ann
  have hinf_dim : finrank K ↥(coordinateHyperplane z₀ ⊓ L_span) ≤ 1 := by
    have h1 := finrank_coordinateHyperplane_inf z₀ L_span hnot_le
    omega
  have hle_span : Submodule.span K (Set.range φ) ≤ coordinateHyperplane z₀ ⊓ L_span :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hφ_in_L k)
  have h2_le := Submodule.finrank_mono hle_span
  rw [finrank_span_eq_card hφ_li, Fintype.card_fin] at h2_le
  omega

end PureRowAndSevenPureShort

section CrossSpectralAndSixVisibleNullExclusions

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- Arbitrary-`[Field K]` `eight_plane_cross_overlap.md` §1 eq (1) cross-overlap budget:
    if orthogonal rank losses `r_B_loss + r_C_loss ≤ d_card`, full complement ranks satisfy
    `6 - t_x ≤ r_B_full + r_C_full`, and `cross_capacity_joint_substitution_bound` yields
    `11 + r_B_ext + r_C_ext ≤ 21 - (k + d_card)` with `r_B_full ≤ r_B_ext + r_B_loss` and
    `r_C_full ≤ r_C_ext + r_C_loss`, then **`k ≤ 4 + t_x`**. -/
theorem eight_plane_cross_overlap_budget
    (k d_card t_x r_B_full r_C_full r_B_loss r_C_loss r_B_ext r_C_ext : ℕ)
    (horth_loss : r_B_loss + r_C_loss ≤ d_card)
    (hfull_lb : 6 ≤ t_x + r_B_full + r_C_full)
    (hloss_B : r_B_full ≤ r_B_ext + r_B_loss)
    (hloss_C : r_C_full ≤ r_C_ext + r_C_loss)
    (hjoint : 11 + r_B_ext + r_C_ext + k + d_card ≤ 21) :
    k ≤ 4 + t_x := by
  omega

/-- Arbitrary-`[Field K]` `eight_plane_cross_overlap.md` §2 eq (2) spectral-defect rank bound:
    if `B₀, E ≤ (Fin p → K)` have `B₀ ⊓ E = ⊥`, `6 ≤ finrank K B₀`, `finrank K E = δ`, and
    `B₀ ⊔ E ≤ S₀.ker` for `S₀ : (Fin p → K) →ₗ[K] (Fin 6 → K)`, then
    `finrank K S₀.range + 6 + δ ≤ p` (hence `δ ≤ p - 6`, `p = 6 + δ ⇒ S₀ = 0`, and
    `p = 8, δ = 1 ⇒ finrank K S₀.range ≤ 1`). -/
theorem eight_plane_spectral_defect_bound
    (p δ : ℕ) (S₀ : (Fin p → K) →ₗ[K] (Fin 6 → K))
    (B₀ E : Submodule K (Fin p → K))
    (hdisj : B₀ ⊓ E = ⊥) (hB6 : 6 ≤ finrank K B₀) (hEδ : finrank K E = δ)
    (hB_ker : B₀ ≤ S₀.ker) (hE_ker : E ≤ S₀.ker) :
    finrank K S₀.range + 6 + δ ≤ p := by
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq B₀ E
  rw [hdisj, finrank_bot, add_zero, hEδ] at hsup_dim
  have hker_le : B₀ ⊔ E ≤ S₀.ker := sup_le hB_ker hE_ker
  have hmono := Submodule.finrank_mono hker_le
  have hrk := S₀.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  omega

private lemma dual_in_L_forces_unique_external_orth_w61
    {G_act : Type*} [Fintype G_act] (hG4 : Fintype.card G_act = 4)
    (α : G_act → (Fin 3 → K)) (L : Submodule K (Fin 3 → K)) (hL2 : finrank K L ≤ 2)
    (D_dual : G_act → Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hD_dim : ∀ g, finrank K (D_dual g) = 2)
    (hD_disj : ∀ (S : Finset G_act), finrank K ↥(⨆ g : S, D_dual g.1) = ∑ g : S, finrank K (D_dual g.1))
    (hD_in_L : ∀ g, α g ∈ L → ∀ M ∈ D_dual g, M.transpose ∈ matricesInto (S := Fin 3) L)
    (h_ext_le1 : (Finset.univ.filter (fun g : G_act => α g ∉ L)).card ≤ 1)
    (B_dual : G_act → Submodule K (Matrix (Fin 3) (Fin 3) K))
    (h_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ∀ M ∈ D_dual g₁, ∀ b ∈ B_dual g₂, trace (M.transpose * b) = 0) :
    finrank K L = 2 ∧ ∃ R : G_act, α R ∉ L ∧
      ∀ b ∈ B_dual R, ∀ z : Fin 3 → K, b *ᵥ z ∈ coordinateOrthogonal L := by
  classical
  let W_L : Submodule K (Matrix (Fin 3) (Fin 3) K) := {
    carrier := {M | M.transpose ∈ matricesInto (S := Fin 3) L}
    add_mem' := fun ha hb => by
      simp only [Set.mem_ofPred_eq, Matrix.transpose_add] at ha hb ⊢
      exact (matricesInto (S := Fin 3) L).add_mem ha hb
    zero_mem' := by simp
    smul_mem' := fun r a ha => by
      simp only [Set.mem_ofPred_eq, Matrix.transpose_smul] at ha ⊢
      exact (matricesInto (S := Fin 3) L).smul_mem r ha }
  have hWL_dim : finrank K W_L = 3 * finrank K L := by
    let e : W_L ≃ₗ[K] matricesInto (S := Fin 3) L := {
      toFun := fun M => ⟨M.1.transpose, M.2⟩
      invFun := fun M => ⟨M.1.transpose, by
        change M.1.transpose.transpose ∈ matricesInto (S := Fin 3) L
        rw [Matrix.transpose_transpose]
        exact M.2⟩
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_add' := fun M₁ M₂ => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp }
    rw [e.finrank_eq, finrank_matricesInto, Fintype.card_fin]
  let in_set := Finset.univ.filter (fun g : G_act => α g ∈ L)
  let ext_set := Finset.univ.filter (fun g : G_act => α g ∉ L)
  have hpart : in_set.card + ext_set.card = 4 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G_act))
      (fun g => α g ∈ L)
    rw [Finset.card_univ, hG4] at h1
    exact h1
  have hin_ge3 : 3 ≤ in_set.card := by change ext_set.card ≤ 1 at h_ext_le1; omega
  have hin_le_WL : (⨆ g : in_set, D_dual g.1) ≤ W_L :=
    iSup_le (fun g M hM => hD_in_L g.1 (Finset.mem_filter.mp g.2).2 M hM)
  have hSin_dim : finrank K ↥(⨆ g : in_set, D_dual g.1) = 2 * in_set.card := by
    rw [hD_disj in_set]
    have h2 : (∑ g : in_set, finrank K (D_dual g.1)) = ∑ _g : in_set, 2 :=
      Finset.sum_congr rfl (fun g _ => hD_dim g.1)
    rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe, mul_comm]
  have hmono_WL := Submodule.finrank_mono hin_le_WL
  rw [hSin_dim, hWL_dim] at hmono_WL
  have hin_eq3 : in_set.card = 3 := by omega
  have hL_eq2 : finrank K L = 2 := by omega
  have hWL_6 : finrank K W_L = 6 := by rw [hWL_dim, hL_eq2]
  have hSin_eq_WL : (⨆ g : in_set, D_dual g.1) = W_L :=
    Submodule.eq_of_le_of_finrank_eq hin_le_WL (by rw [hSin_dim, hin_eq3, hWL_6])
  have hext_eq1 : ext_set.card = 1 := by omega
  obtain ⟨R, hR_mem⟩ := Finset.card_pos.mp (by omega : 0 < ext_set.card)
  have hR_not : α R ∉ L := (Finset.mem_filter.mp hR_mem).2
  refine ⟨hL_eq2, R, hR_not, fun b hb z v hv => ?_⟩
  have hM_WL : vecMulVec v z ∈ W_L := by
    change (vecMulVec v z).transpose ∈ matricesInto (S := Fin 3) L
    rw [mem_matricesInto]
    rintro _ ⟨x, rfl⟩
    change x ᵥ* (vecMulVec v z).transpose ∈ L
    rw [transpose_vecMulVec]
    have hx : x ᵥ* vecMulVec z v = (x ⬝ᵥ z) • v := by
      ext j; simp [Matrix.vecMul, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [hx]
    exact L.smul_mem _ hv
  have hM_Sin : vecMulVec v z ∈ ⨆ g : in_set, D_dual g.1 := by
    rw [hSin_eq_WL]; exact hM_WL
  have hzero_tr : trace ((vecMulVec v z).transpose * b) = 0 := by
    have hker_le : (⨆ g : in_set, D_dual g.1) ≤
        { carrier := {M | trace (M.transpose * b) = 0}
          add_mem' := fun {a c} ha hc => by
            simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, trace_add] at ha hc ⊢
            rw [ha, hc, add_zero]
          zero_mem' := by simp
          smul_mem' := fun r a ha => by
            simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.smul_mul, trace_smul,
              smul_eq_mul] at ha ⊢
            rw [ha, mul_zero] } := by
      apply iSup_le
      intro g M hM
      have hgR : g.1 ≠ R := fun heq => hR_not (heq ▸ (Finset.mem_filter.mp g.2).2)
      exact h_orth g.1 R hgR M hM b hb
    exact hker_le hM_Sin
  have htr_dot : trace ((vecMulVec v z).transpose * b) = v ⬝ᵥ (b *ᵥ z) := by
    rw [transpose_vecMulVec]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  change v ⬝ᵥ (b *ᵥ z) = 0
  rw [← htr_dot, hzero_tr]

/-- Arbitrary-`[Field K]` `eight_plane_six_collinear_axes.md` §4 (`p = 6, δ = 0`, 1-D hidden null
    direction `K β`) terminal dual contradiction:
    for `4` active `(2, 1)` groups (`D_dual g`, `dim = 2`), `L ≤ (Fin 3 → K)` (`dim ≤ 2`), and at most
    `1` external active group (`α g ∉ L`), forces `dim L = 2` and a unique external group `R` whose
    second-factor null evaluations `B_R *ᵥ z_*` lie inside `coordinateOrthogonal L`, colliding with
    `β ∈ {b *ᵥ z_* | b ∈ B_R}` vs `∃ h ∈ L, h ⬝ᵥ β = 1`! -/
theorem eight_plane_six_collinear_null_contradiction
    {G_act : Type*} [Fintype G_act] (hG4 : Fintype.card G_act = 4)
    (α : G_act → (Fin 3 → K)) (L : Submodule K (Fin 3 → K)) (hL2 : finrank K L ≤ 2)
    (D_dual B_dual : G_act → Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hD_dim : ∀ g, finrank K (D_dual g) = 2)
    (hD_disj : ∀ (S : Finset G_act), finrank K ↥(⨆ g : S, D_dual g.1) = ∑ g : S, finrank K (D_dual g.1))
    (hD_in_L : ∀ g, α g ∈ L → ∀ M ∈ D_dual g, M.transpose ∈ matricesInto (S := Fin 3) L)
    (h_ext_le1 : (Finset.univ.filter (fun g : G_act => α g ∉ L)).card ≤ 1)
    (h_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ∀ M ∈ D_dual g₁, ∀ b ∈ B_dual g₂, trace (M.transpose * b) = 0)
    (β zStar : Fin 3 → K)
    (hLβ : ∃ h ∈ L, h ⬝ᵥ β = 1)
    (hB_null : ∀ g : G_act, α g ∉ L → ∃ b ∈ B_dual g, b *ᵥ zStar = β) :
    False := by
  obtain ⟨_, R, hR, hBR_orth⟩ := dual_in_L_forces_unique_external_orth_w61 hG4 α L hL2 D_dual hD_dim
    hD_disj hD_in_L h_ext_le1 B_dual h_orth
  obtain ⟨b, hb, hb_eq⟩ := hB_null R hR
  obtain ⟨h, hhL, hhβ⟩ := hLβ
  have hzero : h ⬝ᵥ β = 0 := by rw [← hb_eq]; exact hBR_orth b hb zStar h hhL
  rw [hhβ] at hzero
  exact one_ne_zero hzero

/-- Arbitrary-`[Field K]` `eight_plane_six_independent_axes.md` §4 (`p = 6, δ = 0`, 2-D hidden null
    directions) terminal dual contradiction:
    the unique external active group `R` satisfies `B_R *ᵥ z_* ≤ coordinateOrthogonal L`
    (`finrank = 3 - 2 = 1`), contradicting `finrank {b *ᵥ z_* | b ∈ B_R} = 2`! -/
theorem eight_plane_six_independent_null_contradiction
    {G_act : Type*} [Fintype G_act] (hG4 : Fintype.card G_act = 4)
    (α : G_act → (Fin 3 → K)) (L : Submodule K (Fin 3 → K)) (hL2 : finrank K L ≤ 2)
    (D_dual B_dual : G_act → Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hD_dim : ∀ g, finrank K (D_dual g) = 2)
    (hD_disj : ∀ (S : Finset G_act), finrank K ↥(⨆ g : S, D_dual g.1) = ∑ g : S, finrank K (D_dual g.1))
    (hD_in_L : ∀ g, α g ∈ L → ∀ M ∈ D_dual g, M.transpose ∈ matricesInto (S := Fin 3) L)
    (h_ext_le1 : (Finset.univ.filter (fun g : G_act => α g ∉ L)).card ≤ 1)
    (h_orth : ∀ g₁ g₂, g₁ ≠ g₂ → ∀ M ∈ D_dual g₁, ∀ b ∈ B_dual g₂, trace (M.transpose * b) = 0)
    (zStar : Fin 3 → K)
    (hB_null2 : ∀ g : G_act, α g ∉ L →
      2 ≤ finrank K ((B_dual g).map (evalMulVecW61 zStar))) :
    False := by
  obtain ⟨hL_eq2, R, hR, hBR_orth⟩ := dual_in_L_forces_unique_external_orth_w61 hG4 α L hL2 D_dual
    hD_dim hD_disj hD_in_L h_ext_le1 B_dual h_orth
  have hle_orth : (B_dual R).map (evalMulVecW61 zStar) ≤ coordinateOrthogonal L := by
    rintro _ ⟨b, hb, rfl⟩
    exact hBR_orth b hb zStar
  have horth_dim : finrank K (coordinateOrthogonal L) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hL_eq2]
  have hmono := Submodule.finrank_mono hle_orth
  have h2 := hB_null2 R hR
  omega

end CrossSpectralAndSixVisibleNullExclusions
end MMRank.ExactAlgorithm
