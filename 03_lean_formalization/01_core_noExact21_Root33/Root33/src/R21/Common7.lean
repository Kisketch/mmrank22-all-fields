import R21.KoszulSmall
import Cap.WP1A_PlaneCapSevenComplete
import Cap.WP1B_CommonRow8Exclusion
import MMRank.RankOneMatrixSpaces
import MMRank.TraceDuality
set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open MMRank Matrix Module WP1A
open scoped Classical BigOperators

universe uK

section CommonRow7Helpers

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private abbrev CR7Vec (K : Type uK) := Fin 3 → K
private abbrev CR7Mat (K : Type uK) := Matrix (Fin 3) (Fin 3) K

private def rowLineCR7 (f : CR7Vec K) : Submodule K (CR7Mat K) :=
  ((vecMulVecBilin K K).flip f).range

private lemma mem_rowLineCR7 (f : CR7Vec K) (M : CR7Mat K) :
    M ∈ rowLineCR7 f ↔ ∃ q : CR7Vec K, vecMulVec q f = M := Iff.rfl

private lemma finrank_rowLineCR7 {f : CR7Vec K} (hf : f ≠ 0) :
    finrank K (rowLineCR7 f) = 3 := by
  have hinj : Function.Injective ((vecMulVecBilin K K).flip f : CR7Vec K →ₗ[K] CR7Mat K) := by
    intro q₁ q₂ h
    obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by simpa [funext_iff] using hf
    ext r; exact mul_right_cancel₀ hk (congrFun (congrFun h r) k)
  rw [rowLineCR7, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma vecMulVec_add_cr7 (a b c : CR7Vec K) :
    vecMulVec a (b + c) = vecMulVec a b + vecMulVec a c := by
  ext r k; simp [vecMulVec_apply]; ring

private lemma vecMulVec_smul_cr7 (t : K) (a b : CR7Vec K) :
    vecMulVec a (t • b) = t • vecMulVec a b := by
  ext r k; simp [vecMulVec_apply]; ring

private lemma smul_vecMulVec_cr7 (t : K) (a b : CR7Vec K) :
    vecMulVec (t • a) b = t • vecMulVec a b := by
  ext r k; simp [vecMulVec_apply]; ring

private lemma trace_transpose_mul_vecMulVec_cr7 (M : CR7Mat K) (y f : CR7Vec K) :
    trace (M.transpose * vecMulVec y f) = y ⬝ᵥ (M *ᵥ f) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma trace_mul_vecMulVec_cr7 (M : CR7Mat K) (y x : CR7Vec K) :
    trace (M * vecMulVec y x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma vecMul_vecMulVec_cr7 (u a b : CR7Vec K) :
    u ᵥ* vecMulVec a b = (u ⬝ᵥ a) • b := by
  ext j; simp [Matrix.vecMul, dotProduct, vecMulVec, mul_comm, mul_left_comm, Finset.mul_sum]

private lemma vecMulVec_mulVec_cr7 (a b c : CR7Vec K) :
    vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i; simp [Matrix.mulVec, dotProduct, vecMulVec, mul_comm, mul_left_comm, Finset.mul_sum]

private lemma vecMulVec_mul_cr7 (a b : CR7Vec K) (B : CR7Mat K) :
    vecMulVec a b * B = vecMulVec a (b ᵥ* B) := by
  ext p q; simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum]

private lemma trace_mul_single_one_cr7 (A : CR7Mat K) (r c : Fin 3) :
    trace (A * Matrix.single c r (1 : K)) = A r c := by
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]

private lemma rank_vecMulVec_le_one_cr7 (u v : CR7Vec K) :
    (vecMulVec u v).rank ≤ 1 := by
  rw [matrix_rank_eq_finrank_rowRange]
  have hle : (vecMulVec u v).vecMulLinear.range ≤ Submodule.span K {v} := by
    rintro _ ⟨r, rfl⟩
    change r ᵥ* vecMulVec u v ∈ Submodule.span K {v}
    rw [vecMul_vecMulVec_cr7]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hm := Submodule.finrank_mono hle
  by_cases hv : v = 0
  · subst hv
    have hsp0 : Submodule.span K ({(0 : CR7Vec K)} : Set (CR7Vec K)) = ⊥ := by simp
    rw [hsp0, finrank_bot] at hm; exact hm.trans (Nat.zero_le 1)
  · rw [finrank_span_singleton hv] at hm; exact hm

private lemma sum_card_fiber_eq_card_cr7 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) :
    (∑ b : β, (Finset.univ.filter (fun a : α => g a = b)).card) = Fintype.card α := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) (g := g) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
  simpa [Finset.card_univ] using h

private lemma card_filter_add_card_filter_not_cr7 {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter (fun a => ¬ p a)).card = Fintype.card α := by
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) p (fun _ => (1 : ℕ))
  simpa [Finset.card_univ] using h

private lemma ncard_diff_of_subset_cr7 {α : Type*} [Fintype α] {A B : Set α} (hAB : A ⊆ B) :
    (B \ A).ncard + A.ncard = B.ncard := by
  classical
  have h1 : B.ncard = (Finset.univ.filter (fun x : α => x ∈ B)).card := by
    rw [← Set.fintypeCard_eq_ncard B]; simp [Fintype.card_subtype]
  have h2 : A.ncard = (Finset.univ.filter (fun x : α => x ∈ A)).card := by
    rw [← Set.fintypeCard_eq_ncard A]; simp [Fintype.card_subtype]
  have h3 : (B \ A).ncard = (Finset.univ.filter (fun x : α => x ∈ B ∧ x ∉ A)).card := by
    rw [← Set.fintypeCard_eq_ncard (B \ A)]; simp [Fintype.card_subtype, Set.mem_diff]
  rw [h1, h2, h3]
  have hsp := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun x : α => x ∈ B)) (fun x : α => x ∈ A) (fun _ => (1 : ℕ))
  have hf1 : (Finset.univ.filter (fun x : α => x ∈ B)).filter (fun x : α => x ∈ A) =
      Finset.univ.filter (fun x : α => x ∈ A) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hAB h, h⟩⟩
  have hf2 : (Finset.univ.filter (fun x : α => x ∈ B)).filter (fun x : α => ¬ x ∈ A) =
      Finset.univ.filter (fun x : α => x ∈ B ∧ x ∉ A) := by
    ext x; simp [Finset.mem_filter]
  rw [hf1, hf2] at hsp
  simpa [add_comm] using hsp

private lemma map_comap_subtype_eq_cr7 {V : Type*} [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (h : T ≤ S) :
    (T.comap S.subtype).map S.subtype = T := by
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h]

private lemma map_iSup_eq_cr7 {V W ι : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : ι → Submodule K V) :
    (⨆ i : ι, S i).map f = ⨆ i : ι, (S i).map f := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    exact iSup_le fun i => Submodule.map_le_iff_le_comap.mp (le_iSup (fun j => (S j).map f) i)
  · exact iSup_le fun i => Submodule.map_mono (le_iSup S i)

/-- Every matrix `alg.V i` (and `alg.W i`) in a length-21 exact algorithm is nonzero. -/
private lemma V_ne_zero_of_len21_cr7
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21) (i₀ : I) :
    alg.V i₀ ≠ 0 := by
  intro h0
  let I' := {i : I // i ≠ i₀}
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I' := {
    U := fun i => alg.U i.1, V := fun i => alg.V i.1, W := fun i => alg.W i.1
    exact_formula := fun A B => by
      have hf := alg.exact_formula A B
      change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at hf
      rw [hf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), h0, Matrix.zero_mul,
        trace_zero, mul_zero, zero_smul, zero_add]
      change ∑ x ∈ Finset.univ.erase i₀, (trace (alg.U x * A) * trace (alg.V x * B)) • alg.W x =
        ∑ i : I', (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) • alg.W i.1
      exact Finset.sum_subtype (Finset.univ.erase i₀)
        (fun i => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _)))
        (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i) }
  have h21 := alg'.length_bound_twenty_one rfl rfl rfl
  have h20 : Fintype.card I' = 20 := by
    have hsp := Fintype.card_subtype_compl (fun i : I => i = i₀)
    have hu : Fintype.card {x : I // x = i₀} = 1 := Fintype.card_unique
    change Fintype.card I' = Fintype.card I - Fintype.card {x : I // x = i₀} at hsp
    rw [hl, hu] at hsp; exact hsp
  omega

private lemma W_ne_zero_of_len21_cr7
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21) (i₀ : I) :
    alg.W i₀ ≠ 0 :=
  V_ne_zero_of_len21_cr7 alg.rotate hl i₀

/-- Basis-change conjugation of an `ExactAlgorithm`. -/
private def conjAlgCR7
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (P Q R : (CR7Mat K)ˣ) : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I where
  U i := P.val * alg.U i * Q.inv
  V i := Q.val * alg.V i * R.inv
  W i := R.val * alg.W i * P.inv
  exact_formula A B := by
    change B * A = ∑ i : I,
      (trace (P.val * alg.U i * Q.inv * A) * trace (Q.val * alg.V i * R.inv * B)) •
        (R.val * alg.W i * P.inv)
    have h1 := alg.exact_formula (Q.inv * A * P.val) (R.inv * B * Q.val)
    change (R.inv * B * Q.val) * (Q.inv * A * P.val) =
      ∑ i : I, (trace (alg.U i * (Q.inv * A * P.val)) *
        trace (alg.V i * (R.inv * B * Q.val))) • alg.W i at h1
    have h2 := congrArg (fun M => R.val * M * P.inv) h1
    simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at h2
    have hlhs : R.val * ((R.inv * B * Q.val) * (Q.inv * A * P.val)) * P.inv = B * A := by
      calc R.val * ((R.inv * B * Q.val) * (Q.inv * A * P.val)) * P.inv
          = (R.val * R.inv) * B * (Q.val * Q.inv) * A * (P.val * P.inv) := by
            simp only [Matrix.mul_assoc]
        _ = B * A := by rw [R.val_inv, Q.val_inv, P.val_inv]; simp
    rw [hlhs] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htrU : trace (alg.U i * (Q.inv * A * P.val)) = trace (P.val * alg.U i * Q.inv * A) := by
      rw [Matrix.trace_mul_comm (P.val * alg.U i * Q.inv) A]
      calc trace (alg.U i * (Q.inv * A * P.val))
          = trace ((alg.U i * Q.inv * A) * P.val) := by simp only [Matrix.mul_assoc]
        _ = trace (P.val * (alg.U i * Q.inv * A)) := Matrix.trace_mul_comm _ _
        _ = trace (A * (P.val * alg.U i * Q.inv)) := by
            rw [Matrix.trace_mul_comm A]; simp only [Matrix.mul_assoc]
    have htrV : trace (alg.V i * (R.inv * B * Q.val)) = trace (Q.val * alg.V i * R.inv * B) := by
      rw [Matrix.trace_mul_comm (Q.val * alg.V i * R.inv) B]
      calc trace (alg.V i * (R.inv * B * Q.val))
          = trace ((alg.V i * R.inv * B) * Q.val) := by simp only [Matrix.mul_assoc]
        _ = trace (Q.val * (alg.V i * R.inv * B)) := Matrix.trace_mul_comm _ _
        _ = trace (B * (Q.val * alg.V i * R.inv)) := by
            rw [Matrix.trace_mul_comm B]; simp only [Matrix.mul_assoc]
    rw [htrU, htrV]

/-- Invertible `3×3` matrix whose first column is `v ≠ 0`. -/
private lemma exists_unit_col0_cr7 (v : CR7Vec K) (hv : v ≠ 0) :
    ∃ M : (CR7Mat K)ˣ, (fun r => M.val r 0) = v := by
  have h1 : finrank K (Submodule.span K ({v} : Set (CR7Vec K))) ≤ 2 := by
    rw [finrank_span_singleton hv]; omega
  obtain ⟨w, hw⟩ := extend_vec_outside_span_w62 (Submodule.span K {v}) h1
  have hli : LinearIndependent K ![v, w] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hv, hb⟩
    · exfalso; apply hw
      have h2 : b • w = (-a) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
      refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), ?_⟩
      calc -(b⁻¹ * a) • v = b⁻¹ • ((-a) • v) := by rw [smul_smul]; ring_nf
        _ = b⁻¹ • (b • w) := by rw [h2]
        _ = w := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
  obtain ⟨M, hM0, _⟩ := exists_unit_cols_from_pair_w62 v w hli
  exact ⟨M, hM0⟩

/-- Helper: `M ∈ crossSubspace s y` translated into `cross_uv_substitution_le_ten_w64`
    on `alg.rotate` (`alg.rotate.U = alg.V`, `alg.rotate.V = alg.W`, `alg.rotate.W = alg.U`). -/
private lemma cr7_cross_uv_for_V_cross
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (s y : CR7Vec K) (hs : s ≠ 0) (hy : y ≠ 0) :
    let I_cross : Set I := {i : I | alg.V i ∈ crossSubspace s y}
    let J_c : Set I := I_crossᶜ
    11 + finrank K (Submodule.span K (Set.range (fun j : J_c => s ᵥ* alg.W j.1))) +
        finrank K (Submodule.span K (Set.range (fun j : J_c => alg.U j.1 *ᵥ y))) ≤
      21 - I_cross.ncard := by
  intro I_cross J_c
  obtain ⟨Q, hQ0⟩ := exists_unit_col0_cr7 y hy
  obtain ⟨R_t, hRt0⟩ := exists_unit_col0_cr7 s hs
  let R : (CR7Mat K)ˣ := {
    val := R_t.val.transpose
    inv := R_t.inv.transpose
    val_inv := by rw [← Matrix.transpose_mul, R_t.inv_val, Matrix.transpose_one]
    inv_val := by rw [← Matrix.transpose_mul, R_t.val_inv, Matrix.transpose_one] }
  -- `Q.val *ᵥ e₀ = y` (`Q.inv *ᵥ y = e₀`) and `e₀ ᵥ* R.val = s` (`s ᵥ* R.inv = e₀`)!
  have hQy : Q.inv *ᵥ y = Pi.single 0 (1 : K) := by
    have h1 : Q.val *ᵥ Pi.single 0 (1 : K) = y := by
      ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, ← hQ0]
    rw [← h1, Matrix.mulVec_mulVec, Q.inv_val, Matrix.one_mulVec]
  have hRs : s ᵥ* R.inv = Pi.single 0 (1 : K) := by
    have h1 : Pi.single 0 (1 : K) ᵥ* R.val = s := by
      ext c; simp [R, Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.transpose_apply, ← hRt0]
    rw [← h1, Matrix.vecMul_vecMul, R.val_inv, Matrix.vecMul_one]
  let alg' := conjAlgCR7 alg.rotate Q⁻¹ R⁻¹ (1 : (CR7Mat K)ˣ)
  -- `alg'.U i = Q.inv * alg.V i * R.val`? Wait: `Q⁻¹.val = Q.inv`, `R⁻¹.inv = R.val`!
  -- Wait: for `vecMulVec y f + vecMulVec g s`:
  -- `Q.inv * (vecMulVec y f + vecMulVec g s) * R.inv` = `vecMulVec e₀ (f ᵥ* R.inv) + vecMulVec (Q.inv *ᵥ g) e₀`!!
  -- So we want `P_conj = Q⁻¹`, `Q_conj = R`, `R_conj = 1`!
  let alg0 := conjAlgCR7 alg.rotate Q⁻¹ R (1 : (CR7Mat K)ˣ)
  -- Check `alg0.U i = Q.inv * alg.V i * R.inv`, `alg0.V i = R.val * alg.W i`, `alg0.W i = alg.U i * Q.val`!
  have hI_eq : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg0.U i r c = 0} = I_cross := by
    ext i; constructor
    · intro hi
      let M := alg0.U i
      have hM : M = vecMulVec (Pi.single 0 1) (M 0) +
          vecMulVec (fun r => if r = 0 then 0 else M r 0) (Pi.single 0 1) := by
        ext r c
        by_cases hr : r = 0
        · subst hr; dsimp only [M]; simp [vecMulVec_apply]
        · by_cases hc : c = 0
          · subst hc; dsimp only [M]; simp [vecMulVec_apply, hr]
          · dsimp only [M]; simp [vecMulVec_apply, hr, hc, hi r c hr hc]
      have hV : alg.V i = Q.val * M * R.val := by
        change alg.V i = Q.val * (Q.inv * alg.V i * R.inv) * R.val
        calc alg.V i = (Q.val * Q.inv) * alg.V i * (R.inv * R.val) := by rw [Q.val_inv, R.inv_val]; simp
          _ = Q.val * (Q.inv * alg.V i * R.inv) * R.val := by simp only [Matrix.mul_assoc]
      change alg.V i ∈ crossSubspace s y
      rw [hV, hM, Matrix.mul_add, Matrix.add_mul]
      refine ⟨M 0 ᵥ* R.val, Q.val *ᵥ (fun r => if r = 0 then 0 else M r 0), ?_⟩
      congr 1
      · rw [Matrix.mul_vecMulVec, vecMulVec_mul]
        have hQ1 : Q.val *ᵥ Pi.single 0 (1 : K) = y := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, ← hQ0]
        rw [hQ1]
      · rw [Matrix.mul_vecMulVec, vecMulVec_mul]
        have hR1 : Pi.single 0 (1 : K) ᵥ* R.val = s := by
          ext c; simp [R, Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.transpose_apply, ← hRt0]
        rw [hR1]
    · rintro ⟨f, g, hV⟩ r c hr hc
      change (Q.inv * alg.V i * R.inv) r c = 0
      rw [hV, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, vecMulVec_mul,
        Matrix.mul_vecMulVec, vecMulVec_mul, hQy, hRs]
      simp [Matrix.add_apply, vecMulVec_apply, Pi.single_apply, hr, hc]
  have hsub := cross_uv_substitution_le_ten_w64 alg0 hl
  dsimp only at hsub
  -- Match the two finranks!
  have hβ_eq : ∀ j : I, alg0.V j 0 = s ᵥ* alg.W j := by
    intro j; ext c
    change (R.val * alg.W j * (1 : CR7Mat K)) 0 c = (s ᵥ* alg.W j) c
    rw [Matrix.mul_one]
    simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, R, Matrix.transpose_apply, ← hRt0]
  have hγ_eq : ∀ j : I, (fun r => alg0.W j r 0) = alg.U j *ᵥ y := by
    intro j; ext r
    change ((1 : CR7Mat K) * alg.U j * Q.val) r 0 = (alg.U j *ᵥ y) r
    rw [Matrix.one_mul]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← hQ0]
  have hsp1 : Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg0.U i r c = 0}ᶜ : Set I) => alg0.V l.1 0)) =
      Submodule.span K (Set.range (fun j : J_c => s ᵥ* alg.W j.1)) := by
    congr 1; ext v; simp [hI_eq, hβ_eq, J_c]
  have hsp2 : Submodule.span K (Set.range (fun l : ({i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg0.U i r c = 0}ᶜ : Set I) => fun r => alg0.W l.1 r 0)) =
      Submodule.span K (Set.range (fun j : J_c => alg.U j.1 *ᵥ y)) := by
    congr 1; ext v; simp [hI_eq, hγ_eq, J_c]
  rw [hsp1, hsp2, hI_eq] at hsub
  exact hsub

/-- Direct-sum projections from `⨆ g, S g = ⊤` and `∑ g, finrank (S g) = finrank V`. -/
private lemma exists_direct_sum_projections_cr7
    {V G_idx : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype G_idx]
    (S : G_idx → Submodule K V)
    (hsup : (⨆ g : G_idx, S g) = ⊤)
    (hsum : (∑ g : G_idx, finrank K (S g)) = finrank K V) :
    ∃ P : G_idx → (V →ₗ[K] V),
      (∀ g v, P g v ∈ S g) ∧
      (∀ v, (∑ g : G_idx, P g v) = v) ∧
      (∀ g, ∀ v ∈ S g, P g v = v) ∧
      (∀ g h, g ≠ h → ∀ v ∈ S h, P g v = 0) := by
  classical
  let σ : (∀ g : G_idx, S g) →ₗ[K] V := {
    toFun := fun x => ∑ g : G_idx, (x g : V)
    map_add' := fun x y => by simp [Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.smul_sum] }
  have hsurj : Function.Surjective σ := by
    rw [← LinearMap.range_eq_top, ← hsup]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sum_mem _ (fun g _ => Submodule.mem_iSup_of_mem g (x g).2)
    · apply iSup_le; intro g v hv
      refine ⟨fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0, ?_⟩
      change ∑ h : G_idx, _ = v
      rw [Finset.sum_eq_single g (fun h _ hne => by simp [hne]) (by simp)]; simp
  have hdim_dom : finrank K (∀ g : G_idx, S g) = finrank K V := by
    rw [Module.finrank_pi_fintype, hsum]
  have hinj : Function.Injective σ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_dom).mpr hsurj
  let e := LinearEquiv.ofBijective σ ⟨hinj, hsurj⟩
  let P : G_idx → (V →ₗ[K] V) := fun g =>
    (S g).subtype.comp ((LinearMap.proj g).comp e.symm.toLinearMap)
  refine ⟨P, fun g v => (e.symm v g).2, fun v => e.apply_symm_apply v, ?_, ?_⟩
  · intro g v hv
    let x : ∀ h : G_idx, S h := fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0
    have hσx : σ x = v := by
      change ∑ h : G_idx, (x h : V) = v
      rw [Finset.sum_eq_single g (fun h _ hne => by simp [x, hne]) (by simp)]; simp [x]
    have hinv : e.symm v = x := e.injective (by rw [e.apply_symm_apply]; exact hσx.symm)
    change (e.symm v g : V) = v; rw [hinv]; simp [x]
  · intro g h hgh v hv
    let x : ∀ k : G_idx, S k := fun k => if hk : k = h then hk ▸ ⟨v, hv⟩ else 0
    have hσx : σ x = v := by
      change ∑ k : G_idx, (x k : V) = v
      rw [Finset.sum_eq_single h (fun k _ hne => by simp [x, hne]) (by simp)]; simp [x]
    have hinv : e.symm v = x := e.injective (by rw [e.apply_symm_apply]; exact hσx.symm)
    change (e.symm v g : V) = 0; rw [hinv]; simp [x, hgh]

/-- 2-label shear contradiction: if `j₁ ≠ j₂ ∈ Gᶜ` have proportional `alg.V` and proportional
    `x₀ ᵥ* alg.U`, shearing `alg.U j₂` into `F ⊗ Y^*` gives an `8`-label common-row plane,
    contradicting `eight_plane_common_row_excluded`! -/
private lemma cr7_shear_same_alpha_prop_V_contradiction [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (CR7Vec K)) (hF : finrank K F = 2)
    (x₀ : CR7Vec K) (hF_eq : F = coordinateHyperplane x₀)
    (s : CR7Vec K) (hs : s ≠ 0)
    (hG7 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 7)
    (hT_cr : ∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (j₁ j₂ : I) (hj12 : j₁ ≠ j₂)
    (hj1 : (alg.U j₁).transpose ∉ matricesInto (S := Fin 3) F)
    (hj2 : (alg.U j₂).transpose ∉ matricesInto (S := Fin 3) F)
    (t lam : K)
    (hU_rel : x₀ ᵥ* alg.U j₂ + t • (x₀ ᵥ* alg.U j₁) = 0)
    (hV_rel : alg.V j₂ = lam • alg.V j₁) :
    False := by
  classical
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I := {
    U := fun i => if i = j₂ then alg.U j₂ + t • alg.U j₁ else alg.U i
    V := alg.V
    W := fun i => if i = j₁ then alg.W j₁ - (t * lam) • alg.W j₂ else alg.W i
    exact_formula := fun A B => by
      change B * A = ∑ i : I,
        (trace ((if i = j₂ then alg.U j₂ + t • alg.U j₁ else alg.U i) * A) *
          trace (alg.V i * B)) • (if i = j₁ then alg.W j₁ - (t * lam) • alg.W j₂ else alg.W i)
      have hf := alg.exact_formula A B
      change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at hf
      rw [hf]
      have hpair (f : I → CR7Mat K) :
          ∑ i : I, f i = f j₁ + f j₂ + ∑ i ∈ (Finset.univ.erase j₁).erase j₂, f i := by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₁),
            ← Finset.add_sum_erase (Finset.univ.erase j₁) f
              (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j₂⟩), add_assoc]
      rw [hpair, hpair]
      congr 1
      · simp only [↓reduceIte, hj12, hj12.symm, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
          hV_rel, smul_eq_mul, smul_sub, add_mul, add_smul, smul_smul]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi2 : i ≠ j₂ := (Finset.mem_erase.mp hi).1
        have hi1 : i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hi1, hi2] }
  let G' : Set I := {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F}
  have hmem_iff (M : CR7Mat K) : M.transpose ∈ matricesInto (S := Fin 3) F ↔ x₀ ᵥ* M = 0 := by
    constructor
    · intro hM; ext k
      have hk := (mem_matricesInto F _).mp hM ⟨Pi.single k 1, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose, hF_eq] at hk
      change x₀ ⬝ᵥ (M *ᵥ Pi.single k 1) = 0 at hk
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hk
      exact hk
    · intro hM; apply (mem_matricesInto F _).mpr; rintro _ ⟨v, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose, hF_eq]
      change x₀ ⬝ᵥ (M *ᵥ v) = 0; rw [Matrix.dotProduct_mulVec, hM, zero_dotProduct]
  have hG'_eq : G' = insert j₂ G := by
    ext i; constructor
    · intro hi
      by_cases hi2 : i = j₂
      · exact Or.inl hi2
      · apply Or.inr
        change (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F at hi
        change (alg.U i).transpose ∈ matricesInto (S := Fin 3) F
        simpa [alg', hi2] using hi
    · rintro (hi2 | hiG)
      · rw [hi2]
        change (alg'.U j₂).transpose ∈ matricesInto (S := Fin 3) F
        simp only [alg', ↓reduceIte]
        rw [hmem_iff, Matrix.vecMul_add, Matrix.vecMul_smul, hU_rel]
      · have hi2 : i ≠ j₂ := fun h => hj2 (h ▸ hiG)
        change (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F
        change (alg.U i).transpose ∈ matricesInto (S := Fin 3) F at hiG
        simpa [alg', hi2] using hiG
  have hj2G : j₂ ∉ G := hj2
  have hG'8 : G'.ncard = 8 := by
    rw [hG'_eq, Set.ncard_insert_of_notMem hj2G (Set.toFinite G), hG7]
  have hT'2 : finrank K (alg'.toCoefficients.supportedTests G') = 2 :=
    alg'.eight_plane_supported_tests_dimension_two hl F hF G' hG'8 (fun _ hi => hi)
  have hT'_cr : ∀ v ∈ F, vecMulVec v s ∈ alg'.toCoefficients.supportedTests G' := by
    intro v hvF
    rw [Coefficients.mem_supportedTests]; intro i hiG'
    have hiG : i ∉ G := fun hm => hiG' (hG'_eq ▸ Or.inr hm)
    change trace (alg'.W i * vecMulVec v s) = 0
    by_cases hi1 : i = j₁
    · simp only [alg', if_pos hi1, Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul]
      have h1 : trace (alg.W j₁ * vecMulVec v s) = 0 :=
        (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) j₁ hj1
      have h2 : trace (alg.W j₂ * vecMulVec v s) = 0 :=
        (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) j₂ hj2
      rw [h1, h2, smul_zero, sub_self]
    · simp only [alg', if_neg hi1]
      exact (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) i hiG
  exact eight_plane_common_row_excluded alg' hl F hF s hs hG'8 hT'2 hT'_cr

/-! ### Part A: Rank-9 Lower Bounds for the 3-Slice Quotient Tensor (All Fields `K`, incl. char 2!) -/

/-- The 3 standard traceless `2×2` matrices `S0 = diag(1,-1)`, `S1 = E₀₁`, `S2 = E₁₀` (all fields!). -/
private def sl2Slice (k : Fin 3) : Matrix (Fin 2) (Fin 2) K :=
  match k with
  | 0 => !![1, 0; 0, -1]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 1, 0]

/-- Skew-symmetric `3×3` matrix for `3`-slice Koszul flattening: `skew3 c *ᵥ c = 0` over ALL fields. -/
private def skew3CR7 (c : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, -c 2, c 1; c 2, 0, -c 0; -c 1, c 0, 0]

private lemma skew3CR7_mulVec_self (c : Fin 3 → K) : skew3CR7 c *ᵥ c = 0 := by
  ext r; fin_cases r <;> simp [skew3CR7, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma finrank_range_skew3CR7_le_two (c : Fin 3 → K) :
    finrank K (skew3CR7 c).mulVecLin.range ≤ 2 := by
  by_cases hc : c = 0
  · have h0 : skew3CR7 c = 0 := by ext r k; fin_cases r <;> fin_cases k <;> simp [skew3CR7, hc]
    rw [h0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]; norm_num
  · have hker_pos : 1 ≤ finrank K (skew3CR7 c).mulVecLin.ker := by
      have hm : c ∈ (skew3CR7 c).mulVecLin.ker := skew3CR7_mulVec_self c
      have := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
      rwa [finrank_span_singleton hc] at this
    have hrn := (skew3CR7 c).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega

/-- All-fields (incl. char 2!) rank-9 lower bound for `(sl2Slice 0 ⊗ I_3, sl2Slice 1 ⊗ I_3, sl2Slice 2 ⊗ I_3)`
    via `WP1A.koszul_sl2_kron_mul_inv 3` (`18×18` unimodular `K_1`). -/
private lemma cr7_rank_nine_of_traceless_slices
    {S : Type*} [Fintype S]
    (α : S → Fin 3 → K)
    (u v : S → (Fin 2 × Fin 3 → K))
    (hrep : ∀ (k : Fin 3) (p q : Fin 2 × Fin 3),
      (∑ i : S, α i k * u i p * v i q) =
        if p.2 = q.2 then sl2Slice k p.1 q.1 else 0) :
    9 ≤ Fintype.card S := by
  classical
  -- Map `Fin 3 × Fin 2` onto `Fin 6` via `2 * a + r`:
  let idx6 : Fin 3 × Fin 2 → Fin 6 := fun ar => ⟨2 * ar.1.1 + ar.2.1, by omega⟩
  let aOf : Fin 6 → Fin 3 := fun m => ⟨m.1 / 2, by omega⟩
  let rOf : Fin 6 → Fin 2 := fun m => ⟨m.1 % 2, by omega⟩
  have hK1_entry (m n : Fin 6) (x y : Fin 3) :
      (Matrix.kroneckerMap (· * ·) (WP1A.koszulBaseInt.map (Int.castRingHom K))
        (1 : Matrix (Fin 3) (Fin 3) K)) (m, x) (n, y) =
      ∑ i : S, skew3CR7 (α i) (aOf m) (aOf n) * u i (rOf m, x) * v i (rOf n, y) := by
    have hbase : (WP1A.koszulBaseInt.map (Int.castRingHom K)) m n =
        skew3CR7 (fun k => sl2Slice k (rOf m) (rOf n)) (aOf m) (aOf n) := by
      rw [Matrix.map_apply]
      fin_cases m <;> fin_cases n <;>
        simp [WP1A.koszulBaseInt, skew3CR7, sl2Slice, aOf, rOf, Fin.reduceFinMk, Fin.isValue]
    rw [Matrix.kroneckerMap_apply, hbase]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.one_apply_eq, mul_one]
      have hlin (a b : Fin 3) :
          skew3CR7 (fun k => sl2Slice k (rOf m) (rOf n)) a b =
            ∑ i : S, skew3CR7 (α i) a b * u i (rOf m, x) * v i (rOf n, x) := by
        have hr0 : ∑ i : S, α i 0 * u i (rOf m, x) * v i (rOf n, x) = sl2Slice 0 (rOf m) (rOf n) := by
          simpa using hrep 0 (rOf m, x) (rOf n, x)
        have hr1 : ∑ i : S, α i 1 * u i (rOf m, x) * v i (rOf n, x) = sl2Slice 1 (rOf m) (rOf n) := by
          simpa using hrep 1 (rOf m, x) (rOf n, x)
        have hr2 : ∑ i : S, α i 2 * u i (rOf m, x) * v i (rOf n, x) = sl2Slice 2 (rOf m) (rOf n) := by
          simpa using hrep 2 (rOf m, x) (rOf n, x)
        fin_cases a <;> fin_cases b <;> simp [skew3CR7, hr0, hr1, hr2]
      exact hlin (aOf m) (aOf n)
    · simp only [Matrix.one_apply_ne hxy, mul_zero]
      symm
      have hlin0 (a b : Fin 3) :
          (∑ i : S, skew3CR7 (α i) a b * u i (rOf m, x) * v i (rOf n, y)) = 0 := by
        have hr0 : ∑ i : S, α i 0 * u i (rOf m, x) * v i (rOf n, y) = 0 := by
          simpa [hxy] using hrep 0 (rOf m, x) (rOf n, y)
        have hr1 : ∑ i : S, α i 1 * u i (rOf m, x) * v i (rOf n, y) = 0 := by
          simpa [hxy] using hrep 1 (rOf m, x) (rOf n, y)
        have hr2 : ∑ i : S, α i 2 * u i (rOf m, x) * v i (rOf n, y) = 0 := by
          simpa [hxy] using hrep 2 (rOf m, x) (rOf n, y)
        fin_cases a <;> fin_cases b <;> simp [skew3CR7, hr0, hr1, hr2]
      exact hlin0 (aOf m) (aOf n)
  let K1 : Matrix (Fin 6 × Fin 3) (Fin 6 × Fin 3) K :=
    Matrix.kroneckerMap (· * ·) (WP1A.koszulBaseInt.map (Int.castRingHom K)) (1 : Matrix (Fin 3) (Fin 3) K)
  let K1i : Matrix (Fin 6 × Fin 3) (Fin 6 × Fin 3) K :=
    Matrix.kroneckerMap (· * ·) (WP1A.koszulBaseInvInt.map (Int.castRingHom K)) (1 : Matrix (Fin 3) (Fin 3) K)
  have hinv := (WP1A.koszul_sl2_kron_mul_inv (K := K) 3).1
  -- `K1` is surjective (since `K1 * K1i = 1`), so `finrank K1.mulVecLin.range = 18`:
  have hK1_range18 : finrank K K1.mulVecLin.range = 18 := by
    have hsurj : Function.Surjective K1.mulVecLin := fun w =>
      ⟨K1i *ᵥ w, by change K1 *ᵥ (K1i *ᵥ w) = w; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- Each term `i : S` contributes a subspace `T i` of `finrank ≤ 2`:
  let liftI (i : S) : (Fin 3 → K) →ₗ[K] (Fin 6 × Fin 3 → K) := {
    toFun := fun z mx => z (aOf mx.1) * u i (rOf mx.1, mx.2)
    map_add' := fun z1 z2 => by ext mx; simp [add_mul]
    map_smul' := fun r z => by ext mx; simp [mul_assoc] }
  let T_i (i : S) : Submodule K (Fin 6 × Fin 3 → K) :=
    ((skew3CR7 (α i)).mulVecLin.range).map (liftI i)
  have hTi_le2 (i : S) : finrank K (T_i i) ≤ 2 :=
    (Submodule.finrank_map_le (liftI i) _).trans (finrank_range_skew3CR7_le_two (α i))
  have hK1_le_sup : K1.mulVecLin.range ≤ ⨆ i : S, T_i i := by
    rintro _ ⟨w, rfl⟩
    have heq : K1 *ᵥ w = ∑ i : S, liftI i (skew3CR7 (α i) *ᵥ (fun b => ∑ r : Fin 2, ∑ y : Fin 3,
        v i (r, y) * w (idx6 (b, r), y))) := by
      ext ⟨m, x⟩
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, liftI, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∑ ny : Fin 6 × Fin 3, K1 (m, x) ny * w ny =
          ∑ i : S, (∑ ny : Fin 6 × Fin 3,
            skew3CR7 (α i) (aOf m) (aOf ny.1) * u i (rOf m, x) * v i (rOf ny.1, ny.2) * w ny) := by
        simp_rw [show ∀ ny : Fin 6 × Fin 3, K1 (m, x) ny =
          ∑ i : S, skew3CR7 (α i) (aOf m) (aOf ny.1) * u i (rOf m, x) * v i (rOf ny.1, ny.2)
          from fun ny => hK1_entry m ny.1 x ny.2, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      have hbij : ∑ ny : Fin 6 × Fin 3,
          skew3CR7 (α i) (aOf m) (aOf ny.1) * u i (rOf m, x) * v i (rOf ny.1, ny.2) * w ny =
          ∑ b : Fin 3, ∑ r : Fin 2, ∑ y : Fin 3,
            skew3CR7 (α i) (aOf m) b * (v i (r, y) * w (idx6 (b, r), y)) * u i (rOf m, x) := by
        rw [Fintype.sum_prod_type]
        have h00 : idx6 (0, 0) = 0 := rfl
        have h01 : idx6 (0, 1) = 1 := rfl
        have h10 : idx6 (1, 0) = 2 := rfl
        have h11 : idx6 (1, 1) = 3 := rfl
        have h20 : idx6 (2, 0) = 4 := rfl
        have h21 : idx6 (2, 1) = 5 := rfl
        have h6 : ∀ f : Fin 6 → K, (∑ n : Fin 6, f n) = ∑ b : Fin 3, ∑ r : Fin 2, f (idx6 (b, r)) := by
          intro f
          simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_two, h00, h01, h10, h11, h20, h21]
          ring
        rw [h6]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun y _ => ?_
        have ha : aOf (idx6 (b, r)) = b := by fin_cases b <;> fin_cases r <;> decide
        have hr' : rOf (idx6 (b, r)) = r := by fin_cases b <;> fin_cases r <;> decide
        rw [ha, hr']; ring
      rw [hbij]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    change K1 *ᵥ w ∈ ⨆ i : S, T_i i
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
      ⟨_, ⟨fun b => ∑ r : Fin 2, ∑ y : Fin 3, v i (r, y) * w (idx6 (b, r), y), rfl⟩, rfl⟩
  -- `18 = finrank K1.range ≤ finrank (⨆ i, T_i i) ≤ ∑ i, finrank (T_i i) ≤ 2 * card S`:
  let σT : (∀ i : S, T_i i) →ₗ[K] ↥(⨆ i : S, T_i i) := {
    toFun := fun x => ⟨∑ i : S, (x i : Fin 6 × Fin 3 → K),
      Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (x i).2⟩
    map_add' := fun x y => by apply Subtype.ext; simp [Finset.sum_add_distrib]
    map_smul' := fun r x => by apply Subtype.ext; simp [Finset.smul_sum] }
  have hsurjT : Function.Surjective σT := by
    rintro ⟨w, hw⟩
    have hle : (⨆ i : S, T_i i) ≤ σT.range.map (⨆ i : S, T_i i).subtype := by
      apply iSup_le; intro i z hz
      refine ⟨⟨z, Submodule.mem_iSup_of_mem i hz⟩,
        ⟨fun j => if hj : j = i then hj ▸ ⟨z, hz⟩ else 0, ?_⟩, rfl⟩
      apply Subtype.ext; change ∑ j : S, _ = z
      rw [Finset.sum_eq_single i (fun j _ hne => by simp [hne]) (by simp)]; simp
    obtain ⟨⟨w', hw'⟩, hm', heq⟩ := hle hw
    have : (⟨w, hw⟩ : ↥(⨆ i : S, T_i i)) = ⟨w', hw'⟩ := Subtype.ext heq.symm
    rwa [this]
  have hle_sum : finrank K ↥(⨆ i : S, T_i i) ≤ ∑ i : S, finrank K (T_i i) := by
    have h := LinearMap.finrank_le_finrank_of_surjective hsurjT
    rwa [Module.finrank_pi_fintype] at h
  have hsum2 : (∑ i : S, finrank K (T_i i)) ≤ 2 * Fintype.card S := by
    calc ∑ i : S, finrank K (T_i i) ≤ ∑ _i : S, 2 := Finset.sum_le_sum fun i _ => hTi_le2 i
      _ = 2 * Fintype.card S := by simp [mul_comm]
  have h18 := (Submodule.finrank_mono hK1_le_sup).trans (hle_sum.trans hsum2)
  rw [hK1_range18] at h18
  omega

/-- The 3 upper-triangular `2×2` basis matrices `E₀₀`, `E₀₁`, `E₁₁` (all fields!). -/
private def utSlice (k : Fin 3) : Matrix (Fin 2) (Fin 2) K :=
  match k with
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 0, 1]

/-- All-fields rank-9 lower bound for upper-triangular `2×2` slices tensored with `I_3` (`3 + 6 = 9`). -/
private lemma cr7_rank_nine_of_upper_tri_slices
    {S : Type*} [Fintype S]
    (α : S → Fin 3 → K)
    (u v : S → (Fin 2 × Fin 3 → K))
    (hrep : ∀ (k : Fin 3) (p q : Fin 2 × Fin 3),
      (∑ i : S, α i k * u i p * v i q) =
        if p.2 = q.2 then utSlice k p.1 q.1 else 0) :
    9 ≤ Fintype.card S := by
  classical
  -- Step 1: On slice `k = 2` (`E₁₁ ⊗ I_3`), `{fun x => u i (1, x) | i : S}` spans all 3D `K³`!
  let z_out : S → CR7Vec K := fun i x => u i (1, x)
  have hsp_z : Submodule.span K (Set.range z_out) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : w = ∑ y : Fin 3, w y • (fun x => ∑ i : S, α i 2 * u i (1, x) * v i (1, y)) := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 (y : Fin 3) : (∑ i : S, α i 2 * u i (1, x) * v i (1, y)) = if x = y then 1 else 0 := by
        simpa [utSlice] using hrep 2 (1, x) (1, y)
      simp_rw [h1]; simp
    rw [hw]
    refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
    have hvec : (fun x => ∑ i : S, α i 2 * u i (1, x) * v i (1, y)) =
        ∑ i : S, (α i 2 * v i (1, y)) • z_out i := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z_out]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hvec]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdim3 : 3 ≤ finrank K (Submodule.span K (Set.range z_out)) := by
    rw [hsp_z, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨S3, hS3_card, hS3_li⟩ := pick_span_basis_subset_w64 z_out 3 hdim3
  -- Build a linear map `M : CR7Vec K →ₗ[K] CR7Vec K` sending `z_out i ↦ fun x => u i (0, x)` for all `i ∈ S3`!
  have hS3_span : Submodule.span K (Set.range (fun i : S3 => z_out i.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hS3_li, Fintype.card_coe, hS3_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let bS3 : Basis S3 K (CR7Vec K) := (Basis.span hS3_li).map (LinearEquiv.ofTop _ hS3_span)
  let M_elim : CR7Vec K →ₗ[K] CR7Vec K :=
    bS3.constr K (fun i : S3 => fun x => u i.1 (0, x))
  have hM_elim (i : S3) : M_elim (z_out i.1) = fun x => u i.1 (0, x) := by
    have hb : bS3 i = z_out i.1 := by simp [bS3]
    rw [← hb]; exact bS3.constr_basis K _ i
  -- Step 2: Project `π (w₀, w₁) := w₀ - M_elim w₁` onto `K³`: vanishes on ALL `i ∈ S3`,
  -- and on slices `k ∈ {0, 1}` (`(a x + b y, 0)`) leaves `6`-D inputs `{v i | i ∉ S3}`!
  let S_rem : Finset S := Finset.univ \ S3
  have hrem_card : S_rem.card + 3 = Fintype.card S := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ S3)
    have hle : S3.card ≤ Fintype.card S := Finset.card_le_univ S3
    rw [Finset.card_univ, hS3_card] at h
    change S_rem.card = Fintype.card S - 3 at h
    rw [hS3_card] at hle
    omega
  have hv_span6 : Submodule.span K (Set.range (fun i : S_rem => v i.1)) = ⊤ := by
    rw [eq_top_iff]; intro w _
    -- Prove every functional `q : Fin 2 × Fin 3 → K` orthogonal to `{v i | i ∈ S_rem}` is `0`!
    by_contra hnot
    -- Even simpler: show `finrank (span {v i | i ∈ S_rem}) = 6` via `ker` of evaluation on `Fin 2 × Fin 3 → K`!
    let evV : (Fin 2 × Fin 3 → K) →ₗ[K] (S_rem → K) := {
      toFun := fun q i => v i.1 ⬝ᵥ q
      map_add' := fun q1 q2 => by ext i; exact dotProduct_add _ q1 q2
      map_smul' := fun r q => by ext i; exact dotProduct_smul r _ q }
    have hev_inj : Function.Injective evV := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
      have hq0 : ∀ i : S_rem, v i.1 ⬝ᵥ q = 0 := fun i => congrFun hq i
      -- For `k = 0` (`q (0, ·)`) and `k = 1` (`q (1, ·)`), evaluate `π` on `∑ q(b, y) • T(k, (b, y))`!
      have hkill (k : Fin 2) : (fun x : Fin 3 => q (k, x)) = 0 := by
        let kk : Fin 3 := if k = 0 then 0 else 1
        have hLHS (x : Fin 3) :
            (∑ b : Fin 2, ∑ y : Fin 3, (if x = y then utSlice kk 0 b else 0) * q (b, y)) = q (k, x) := by
          fin_cases k <;> simp [kk, utSlice, Fin.sum_univ_two]
        have hLHS1 (x : Fin 3) :
            (∑ b : Fin 2, ∑ y : Fin 3, (if x = y then utSlice kk 1 b else 0) * q (b, y)) = 0 := by
          fin_cases k <;> simp [kk, utSlice, Fin.sum_univ_two]
        have hvec0 : (fun x : Fin 3 => q (k, x)) =
            ∑ i : S, (α i kk * (v i ⬝ᵥ q)) • (fun x => u i (0, x)) := by
          ext x; rw [← hLHS x]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : ∑ b : Fin 2, ∑ y : Fin 3, (if x = y then utSlice kk 0 b else 0) * q (b, y) =
              ∑ by' : Fin 2 × Fin 3, (∑ i : S, α i kk * u i (0, x) * v i by') * q by' := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by
              rw [hrep kk (0, x) (b, y)]
          rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun by' _ => by ring
        have hvec1 : (0 : CR7Vec K) =
            ∑ i : S, (α i kk * (v i ⬝ᵥ q)) • z_out i := by
          ext x; rw [Pi.zero_apply, ← hLHS1 x]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z_out]
          have h1 : ∑ b : Fin 2, ∑ y : Fin 3, (if x = y then utSlice kk 1 b else 0) * q (b, y) =
              ∑ by' : Fin 2 × Fin 3, (∑ i : S, α i kk * u i (1, x) * v i by') * q by' := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by
              rw [hrep kk (1, x) (b, y)]
          rw [h1]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun by' _ => by ring
        have hsub : (fun x : Fin 3 => q (k, x)) =
            (fun x : Fin 3 => q (k, x)) - M_elim (0 : CR7Vec K) := by simp
        conv_lhs => rw [hsub, hvec0, hvec1, map_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero; intro i _
        by_cases hi : i ∈ S3
        · rw [map_smul, hM_elim ⟨i, hi⟩, sub_self]
        · have hi_rem : i ∈ S_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          simp [hq0 ⟨i, hi_rem⟩]
      ext ⟨b, x⟩
      exact congrFun (hkill b) x
    -- Since `evV` is injective, `6 ≤ S_rem.card`, contradicting `¬ w ∈ span`? Wait: we only need `6 ≤ S_rem.card`!
    -- Wait: let's prove `6 ≤ S_rem.card` directly without `by_contra hnot`!
    exact False.elim (hnot (by
      have hrn := evV.finrank_range_add_finrank_ker
      have hker0 : finrank K evV.ker = 0 := by rw [LinearMap.ker_eq_bot.mpr hev_inj, finrank_bot]
      have h6 : finrank K (Fin 2 × Fin 3 → K) = 6 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      -- `span {v i | i ∈ S_rem} = ⊤` follows from `evV` injective (`orth = ⊥`)!
      have hle_orth : (Submodule.span K (Set.range (fun i : S_rem => v i.1))) = ⊤ := by
        -- Use `coordinateOrthogonal` on `Fin 2 × Fin 3`:
        have horth : coordinateOrthogonal (Submodule.span K (Set.range (fun i : S_rem => v i.1))) = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro q hq
          apply hev_inj; ext i
          simp only [evV, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_zero]
          exact hq (v i.1) (Submodule.subset_span ⟨i, rfl⟩)
        have hdim := finrank_coordinateOrthogonal (Submodule.span K (Set.range (fun i : S_rem => v i.1)))
        rw [horth, finrank_bot, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hdim
        have hle_top : finrank K (Submodule.span K (Set.range (fun i : S_rem => v i.1))) ≤ 6 := by
          have h := Submodule.finrank_le (Submodule.span K (Set.range (fun i : S_rem => v i.1)))
          rwa [h6] at h
        norm_num at hdim
        exact Submodule.eq_top_of_finrank_eq (by rw [h6]; omega)
      rw [hle_orth]; exact Submodule.mem_top))
  have h6le : 6 ≤ S_rem.card := by
    have h1 := finrank_range_le_card (R := K) (fun i : S_rem => v i.1)
    unfold Set.finrank at h1
    rw [hv_span6, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at h1
    exact h1
  omega

/-- Unified all-fields rank-9 lower bound for ANY nonzero `2×2` constraint matrix `H_bar`:
    if `S` rank-1 terms represent the `3`-slice tensor `(M_k ⊗ I_3)` for a basis `{M_0, M_1, M_2}`
    of `{M : Matrix (Fin 2) (Fin 2) K | trace (H_barᵀ * M) = 0}`, then `9 ≤ Fintype.card S`! -/
private lemma cr7_quotient_rank_nine_of_H_bar
    {S : Type*} [Fintype S]
    (H_bar : Matrix (Fin 2) (Fin 2) K) (hH : H_bar ≠ 0)
    (M_sl : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (hM_orth : ∀ k, trace (H_bar.transpose * M_sl k) = 0)
    (hM_li : LinearIndependent K M_sl)
    (α : S → Fin 3 → K)
    (u v : S → (Fin 2 × Fin 3 → K))
    (hrep : ∀ (k : Fin 3) (p q : Fin 2 × Fin 3),
      (∑ i : S, α i k * u i p * v i q) =
        if p.2 = q.2 then M_sl k p.1 q.1 else 0) :
    9 ≤ Fintype.card S := by
  classical
  -- Helper: reducing any invertible change `(P, Q)` on `Fin 2` and invertible basis change `T` on `Fin 3`
  -- transforms `M_sl` into `P * M_sl * Q` (which spans `{M | trace ((P⁻¹ᵀ * H_bar * Q⁻¹ᵀ)ᵀ * M) = 0}`)!
  have h_span3 : Submodule.span K (Set.range M_sl) =
      { carrier := {M | trace (H_bar.transpose * M) = 0}
        zero_mem' := by simp
        add_mem' := fun h1 h2 => by
          change trace (H_bar.transpose * _) = 0; rw [Matrix.mul_add, trace_add, h1, h2, add_zero]
        smul_mem' := fun c _ h1 => by
          change trace (H_bar.transpose * _) = 0; rw [Matrix.mul_smul, trace_smul, h1, smul_zero] } := by
    let orthH : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
      { carrier := {M | trace (H_bar.transpose * M) = 0}
        zero_mem' := by simp
        add_mem' := fun h1 h2 => by
          change trace (H_bar.transpose * _) = 0; rw [Matrix.mul_add, trace_add, h1, h2, add_zero]
        smul_mem' := fun c _ h1 => by
          change trace (H_bar.transpose * _) = 0; rw [Matrix.mul_smul, trace_smul, h1, smul_zero] }
    have hle : Submodule.span K (Set.range M_sl) ≤ orthH :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hM_orth k)
    let φH : Matrix (Fin 2) (Fin 2) K →ₗ[K] K := {
      toFun := fun M => trace (H_bar.transpose * M)
      map_add' := fun M1 M2 => by rw [Matrix.mul_add, trace_add]
      map_smul' := fun c M => by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply, smul_eq_mul] }
    have hφ_ne : φH ≠ 0 := by
      intro hz
      apply hH; ext r c
      have h1 := LinearMap.congr_fun hz (Matrix.single r c 1)
      fin_cases r <;> fin_cases c <;>
        simpa [φH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.single_apply, Fin.sum_univ_two] using h1
    have hdim_orth : finrank K orthH = 3 := by
      have hr1 : finrank K φH.range = 1 := by
        have hle1 : finrank K φH.range ≤ 1 := by
          have := Submodule.finrank_le φH.range; rwa [finrank_self] at this
        have hne0 : φH.range ≠ ⊥ := fun hb => hφ_ne (LinearMap.range_eq_bot.mp hb)
        have hpos : finrank K φH.range ≠ 0 := fun h0 => hne0 (Submodule.finrank_eq_zero.mp h0)
        omega
      have hrn := φH.finrank_range_add_finrank_ker
      rw [hr1, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hrn
      have hker_eq : φH.ker = orthH := rfl
      rw [hker_eq] at hrn; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hM_li, Fintype.card_fin, hdim_orth])
  -- Helper: given invertible `P, Q : (Matrix (Fin 2) (Fin 2) K)ˣ` and target `tgt : Fin 3 → Matrix (Fin 2) (Fin 2) K`
  -- with `∀ k, trace (H_barᵀ * (P.inv * tgt k * Q.inv)) = 0`, we immediately express `tgt k = ∑ l, C k l • (P * M_sl l * Q)`!
  have h_transfer (P Q : (Matrix (Fin 2) (Fin 2) K)ˣ) (tgt : Fin 3 → Matrix (Fin 2) (Fin 2) K)
      (htgt : ∀ k, trace (H_bar.transpose * (P.inv * tgt k * Q.inv)) = 0) :
      ∃ (α' : S → Fin 3 → K) (u' v' : S → (Fin 2 × Fin 3 → K)),
        ∀ (k : Fin 3) (p q : Fin 2 × Fin 3),
          (∑ i : S, α' i k * u' i p * v' i q) =
            if p.2 = q.2 then tgt k p.1 q.1 else 0 := by
    have hmem (k : Fin 3) : P.inv * tgt k * Q.inv ∈ Submodule.span K (Set.range M_sl) := by
      rw [h_span3]; exact htgt k
    have hex (k : Fin 3) : ∃ c : Fin 3 → K, ∑ l : Fin 3, c l • M_sl l = P.inv * tgt k * Q.inv := by
      have hm := hmem k
      rw [← Fintype.range_linearCombination K M_sl] at hm
      exact hm
    choose c hc using hex
    refine ⟨fun i k => ∑ l : Fin 3, c k l * α i l,
            fun i p => ∑ r : Fin 2, P.val p.1 r * u i (r, p.2),
            fun i q => ∑ t : Fin 2, v i (t, q.2) * Q.val t q.1, ?_⟩
    intro k p q
    have hsum : (∑ i : S, (∑ l : Fin 3, c k l * α i l) *
        (∑ r : Fin 2, P.val p.1 r * u i (r, p.2)) *
        (∑ t : Fin 2, v i (t, q.2) * Q.val t q.1)) =
        ∑ l : Fin 3, c k l * ∑ r : Fin 2, ∑ t : Fin 2,
          P.val p.1 r * (∑ i : S, α i l * u i (r, p.2) * v i (t, q.2)) * Q.val t q.1 := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext t; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro i _
      ring
    rw [hsum]
    simp_rw [hrep]
    by_cases hpq : p.2 = q.2
    · simp only [if_pos hpq]
      have hmat : P.val * (∑ l : Fin 3, c k l • M_sl l) * Q.val = tgt k := by
        rw [hc k]
        calc P.val * (P.inv * tgt k * Q.inv) * Q.val
            = (P.val * P.inv) * tgt k * (Q.inv * Q.val) := by simp only [Matrix.mul_assoc]
          _ = tgt k := by rw [P.val_inv, Q.inv_val]; simp
      rw [← hmat]
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun r _ => by ring
    · simp [if_neg hpq]
  -- Now split on `H_bar.det ≠ 0` (rank 2 → traceless Koszul!) vs `H_bar.det = 0` (rank 1 → upper-triangular `3+6=9`!)!
  by_cases hdet : H_bar.det ≠ 0
  · -- Rank 2: set `P = (H_barᵀ)⁻¹` (`P.inv = H_barᵀ`!), `Q = 1`!
    -- Check `trace (H_barᵀ * (P.inv * sl2Slice k * Q.inv))`? Wait: we want `H_barᵀ * P.inv = 1`, so `P = (H_barᵀ)` (`P.inv = (H_barᵀ)⁻¹`)!!
    have hdt : H_bar.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    let uHt := ((Matrix.isUnit_iff_isUnit_det H_bar.transpose).mpr (isUnit_iff_ne_zero.mpr hdt)).unit
    obtain ⟨α', u', v', hrep'⟩ := h_transfer uHt (1 : (Matrix (Fin 2) (Fin 2) K)ˣ) sl2Slice (fun k => by
      have h1 : H_bar.transpose * (uHt.inv * sl2Slice k * (1 : Matrix (Fin 2) (Fin 2) K)) = sl2Slice k := by
        rw [Matrix.mul_one, ← Matrix.mul_assoc, show H_bar.transpose = uHt.val from rfl, uHt.val_inv, Matrix.one_mul]
      rw [show (1 : (Matrix (Fin 2) (Fin 2) K)ˣ).inv = (1 : Matrix (Fin 2) (Fin 2) K) from rfl, h1]
      fin_cases k <;> simp [sl2Slice, Matrix.trace, Matrix.diag_apply])
    exact cr7_rank_nine_of_traceless_slices α' u' v' hrep'
  · -- Rank 1 (`H_bar ≠ 0` and `H_bar.det = 0`): factor `H_bar = vecMulVec p₀ q₀` (`p₀ ≠ 0, q₀ ≠ 0`)!
    push_neg at hdet
    obtain ⟨a₀, b₀, hab⟩ : ∃ a₀ b₀ : Fin 2, H_bar a₀ b₀ ≠ 0 := by
      by_contra! hall; apply hH; ext a b; exact hall a b
    let p₀ : Fin 2 → K := fun a => H_bar a b₀
    let q₀ : Fin 2 → K := fun b => (H_bar a₀ b₀)⁻¹ * H_bar a₀ b
    have hH_fac : H_bar = vecMulVec p₀ q₀ := by
      ext a b
      have hmin : H_bar 0 0 * H_bar 1 1 - H_bar 0 1 * H_bar 1 0 = 0 := by
        simpa [Matrix.det_fin_two] using hdet
      simp only [vecMulVec_apply, p₀, q₀]
      apply mul_left_cancel₀ hab
      have hmin' : H_bar 0 0 * H_bar 1 1 = H_bar 0 1 * H_bar 1 0 := sub_eq_zero.mp hmin
      have hdet_eq : H_bar a₀ b₀ * H_bar a b = H_bar a b₀ * H_bar a₀ b := by
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
        rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;>
          rcases hfin2 a₀ with rfl | rfl <;> rcases hfin2 b₀ with rfl | rfl <;>
          first
            | ring
            | linear_combination hmin
            | linear_combination -hmin
            | (rw [hmin']; ring)
            | (rw [mul_comm (H_bar 1 1) (H_bar 0 0), hmin']; ring)
            | (rw [← hmin']; ring)
            | (rw [mul_comm (H_bar 1 0) (H_bar 0 1), ← hmin']; ring)
      calc H_bar a₀ b₀ * H_bar a b = H_bar a b₀ * H_bar a₀ b := hdet_eq
        _ = (H_bar a₀ b₀ * (H_bar a₀ b₀)⁻¹) * (H_bar a b₀ * H_bar a₀ b) := by
          rw [mul_inv_cancel₀ hab, one_mul]
        _ = H_bar a₀ b₀ * (H_bar a b₀ * ((H_bar a₀ b₀)⁻¹ * H_bar a₀ b)) := by ring
    have hp0 : p₀ ≠ 0 := fun hz => hab (congrFun hz a₀)
    have hq0 : q₀ ≠ 0 := fun hz => hab (by
      have h := congrFun hz b₀; dsimp only [q₀] at h; rw [inv_mul_cancel₀ hab] at h
      exact False.elim ((one_ne_zero : (1 : K) ≠ 0) h))
    -- Build invertible `2×2` matrices `P_inv` (col 1 = `p₀` so `p₀ᵀ * P_inv = ...`? Wait: we want `(P.inv * utSlice k * Q.inv)` killed by `H_barᵀ = vecMulVec q₀ p₀`!).
    -- `trace ((vecMulVec p₀ q₀)ᵀ * (P.inv * M * Q.inv)) = trace (vecMulVec q₀ p₀ * P.inv * M * Q.inv) = (p₀ ᵥ* P.inv) ⬝ᵥ (M *ᵥ (Q.inv *ᵥ q₀))`!
    -- Choose `P` so `p₀ ᵥ* P.inv = e₁` (`![0, 1]`) and `Q` so `Q.inv *ᵥ q₀ = e₀` (`![1, 0]`)!
    -- Then `trace (H_barᵀ * (P.inv * M * Q.inv)) = M 1 0`, which is `0` for `utSlice 0, 1, 2`!!
    have hex_inv2 (v : Fin 2 → K) (hv : v ≠ 0) :
        ∃ U : (Matrix (Fin 2) (Fin 2) K)ˣ, U.inv *ᵥ v = ![1, 0] := by
      by_cases h0 : v 0 ≠ 0
      · let A : Matrix (Fin 2) (Fin 2) K := !![v 0, 0; v 1, 1]
        have hd : A.det ≠ 0 := by simpa [A, Matrix.det_fin_two] using h0
        let uA := ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)).unit
        refine ⟨uA, ?_⟩
        have hAv : A *ᵥ ![1, 0] = v := by ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
        calc uA.inv *ᵥ v = uA.inv *ᵥ (uA.val *ᵥ ![1, 0]) := by rw [← hAv]; rfl
          _ = ![1, 0] := by rw [Matrix.mulVec_mulVec, uA.inv_val, Matrix.one_mulVec]
      · push_neg at h0
        have h1 : v 1 ≠ 0 := fun hz => hv (by ext i; fin_cases i <;> [exact h0; exact hz])
        let A : Matrix (Fin 2) (Fin 2) K := !![0, 1; v 1, 0]
        have hd : A.det ≠ 0 := by simp [A, Matrix.det_fin_two, h1]
        let uA := ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd)).unit
        refine ⟨uA, ?_⟩
        have hAv : A *ᵥ ![1, 0] = v := by ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, h0]
        calc uA.inv *ᵥ v = uA.inv *ᵥ (uA.val *ᵥ ![1, 0]) := by rw [← hAv]; rfl
          _ = ![1, 0] := by rw [Matrix.mulVec_mulVec, uA.inv_val, Matrix.one_mulVec]
    obtain ⟨Q, hQ⟩ := hex_inv2 q₀ hq0
    obtain ⟨pivotUnit, hP0⟩ := hex_inv2 p₀ hp0
    let swap2 : (Matrix (Fin 2) (Fin 2) K)ˣ := {
      val := !![0, 1; 1, 0], inv := !![0, 1; 1, 0]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
    let P : (Matrix (Fin 2) (Fin 2) K)ˣ := {
      val := (pivotUnit.val * swap2.val).transpose
      inv := (swap2.inv * pivotUnit.inv).transpose
      val_inv := by
        rw [← Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pivotUnit.inv, pivotUnit.inv_val,
          Matrix.one_mul, swap2.inv_val, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc swap2.val, swap2.val_inv,
          Matrix.one_mul, pivotUnit.val_inv, Matrix.transpose_one] }
    have hP_row : p₀ ᵥ* P.inv = ![0, 1] := by
      calc p₀ ᵥ* P.inv = (swap2.inv * pivotUnit.inv) *ᵥ p₀ := by
            ext i; simp [P, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; ring
        _ = swap2.inv *ᵥ (pivotUnit.inv *ᵥ p₀) := by rw [Matrix.mulVec_mulVec]
        _ = swap2.inv *ᵥ ![1, 0] := by rw [hP0]
        _ = ![0, 1] := by ext i; fin_cases i <;> simp [swap2, Matrix.mulVec, dotProduct]
    obtain ⟨α', u', v', hrep'⟩ := h_transfer P Q utSlice (fun k => by
      have htr : trace (H_bar.transpose * (P.inv * utSlice k * Q.inv)) =
          (p₀ ᵥ* P.inv) ⬝ᵥ (utSlice k *ᵥ (Q.inv *ᵥ q₀)) := by
        rw [hH_fac]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
          vecMulVec_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [htr, hP_row, hQ]
      fin_cases k <;> simp [utSlice, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    exact cr7_rank_nine_of_upper_tri_slices α' u' v' hrep'

/-! ### Part B: Main Unconditional Theorem `seven_plane_common_row_excluded` -/

theorem seven_plane_noninvariant_bilinear_commutation
    {J Bspace : Type*} [AddCommGroup Bspace] [Module K Bspace]
    (B_J : (J → K) →ₗ[K] Bspace)
    (ℓ : B_J.ker →ₗ[K] K) (_hℓ_surj : Function.Surjective ℓ)
    (D : (Fin 3 → K) →ₗ[K] ((J → K) →ₗ[K] (J → K)))
    (hcomm : ∀ y z : Fin 3 → K, ∀ x : J → K, D y (D z x) = D z (D y x))
    (hDQ_mem : ∀ y : Fin 3 → K, ∀ q : ℓ.ker, D y q.1.1 ∈ B_J.ker)
    (u : (Fin 3 → K) →ₗ[K] Bspace)
    (hBu : ∀ (y : Fin 3 → K) (k : B_J.ker), B_J (D y k.1) = ℓ k • u y)
    (hfail : ∃ (z₀ : Fin 3 → K) (q₀ : ℓ.ker),
      ℓ ⟨D z₀ q₀.1.1, hDQ_mem z₀ q₀⟩ ≠ 0) :
    ∃ (γ : (Fin 3 → K) →ₗ[K] K) (u₀ : Bspace),
      γ ≠ 0 ∧ (∀ y : Fin 3 → K, u y = γ y • u₀) ∧
      (∀ y ∈ γ.ker, ∀ k : B_J.ker, B_J (D y k.1) = 0) := by
  obtain ⟨z₀, q₀, hne0⟩ := hfail
  let c₀ : K := ℓ ⟨D z₀ q₀.1.1, hDQ_mem z₀ q₀⟩
  have hc₀ : c₀ ≠ 0 := hne0
  let γ : (Fin 3 → K) →ₗ[K] K := {
    toFun := fun y => c₀⁻¹ * ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩
    map_add' := fun y₁ y₂ => by
      have hadd : (⟨D (y₁ + y₂) q₀.1.1, hDQ_mem (y₁ + y₂) q₀⟩ : B_J.ker) =
          ⟨D y₁ q₀.1.1, hDQ_mem y₁ q₀⟩ + ⟨D y₂ q₀.1.1, hDQ_mem y₂ q₀⟩ := by
        apply Subtype.ext; change D (y₁ + y₂) q₀.1.1 = D y₁ q₀.1.1 + D y₂ q₀.1.1
        rw [map_add, LinearMap.add_apply]
      rw [hadd, map_add, mul_add]
    map_smul' := fun a y => by
      have hsm : (⟨D (a • y) q₀.1.1, hDQ_mem (a • y) q₀⟩ : B_J.ker) =
          a • ⟨D y q₀.1.1, hDQ_mem y q₀⟩ := by
        apply Subtype.ext; change D (a • y) q₀.1.1 = a • D y q₀.1.1
        rw [map_smul, LinearMap.smul_apply]
      rw [hsm, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
      simp [RingHom.id_apply] }
  have hγ_z₀ : γ z₀ = 1 := by
    change c₀⁻¹ * c₀ = 1
    exact inv_mul_cancel₀ hc₀
  have hγ_ne : γ ≠ 0 := by
    intro hz; have := congrArg (fun f => f z₀) hz; rw [hγ_z₀] at this; exact one_ne_zero this
  refine ⟨γ, u z₀, hγ_ne, ?_, ?_⟩
  · intro y
    have heq1 : B_J (D y (D z₀ q₀.1.1)) = c₀ • u y :=
      hBu y ⟨D z₀ q₀.1.1, hDQ_mem z₀ q₀⟩
    have heq2 : B_J (D z₀ (D y q₀.1.1)) = ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩ • u z₀ :=
      hBu z₀ ⟨D y q₀.1.1, hDQ_mem y q₀⟩
    rw [hcomm y z₀ q₀.1.1] at heq1
    have hbal : c₀ • u y = ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩ • u z₀ := heq1.symm.trans heq2
    calc u y = (c₀⁻¹ * c₀) • u y := by rw [inv_mul_cancel₀ hc₀, one_smul]
      _ = c₀⁻¹ • (c₀ • u y) := mul_smul _ _ _
      _ = c₀⁻¹ • (ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩ • u z₀) := by rw [hbal]
      _ = γ y • u z₀ := by rw [← mul_smul]; rfl
  · intro y hy k
    rw [LinearMap.mem_ker] at hy
    rw [hBu y k]
    have huy : u y = 0 := by
      have := (by
        have heq1 : B_J (D y (D z₀ q₀.1.1)) = c₀ • u y :=
          hBu y ⟨D z₀ q₀.1.1, hDQ_mem z₀ q₀⟩
        have heq2 : B_J (D z₀ (D y q₀.1.1)) = ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩ • u z₀ :=
          hBu z₀ ⟨D y q₀.1.1, hDQ_mem y q₀⟩
        rw [hcomm y z₀ q₀.1.1] at heq1
        have hbal : c₀ • u y = ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩ • u z₀ := heq1.symm.trans heq2
        calc u y = (c₀⁻¹ * c₀) • u y := by rw [inv_mul_cancel₀ hc₀, one_smul]
          _ = c₀⁻¹ • (c₀ • u y) := mul_smul _ _ _
          _ = c₀⁻¹ • (ℓ ⟨D y q₀.1.1, hDQ_mem y q₀⟩ • u z₀) := by rw [hbal]
          _ = γ y • u z₀ := by rw [← mul_smul]; rfl : u y = γ y • u z₀)
      rw [this, hy, zero_smul]
    rw [huy, smul_zero]


private theorem cr7_subrank (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k X] (f : X →ₗ[k] Y) (S : Submodule k X) :
    finrank k ↥(S ⊓ f.ker) + finrank k (S.map f) = finrank k S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq S,Submodule.map_comap_subtype] at h
  rw [Nat.add_comm]; exact h

private theorem cr7_coord (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    (v : X) (hv : v ≠ 0) : ∃ L : (k ∙ v) →ₗ[k] k,
    L ⟨v,Submodule.mem_span_singleton_self v⟩ = 1 ∧ ∀ x, L x = 0 → x = 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hv
  refine ⟨f.domRestrict _,hf,?_⟩
  rintro ⟨x,hx⟩ hzero
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  change f (c • v) = 0 at hzero
  rw [map_smul,hf,smul_eq_mul,mul_one] at hzero
  apply Subtype.ext
  change c • v = 0
  rw [hzero,zero_smul]

private theorem cr7_injective (k X Y : Type*) [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f : X →ₗ[k] Y) (h : ∀ x ∈ f.ker, x = 0) : Function.Injective f := by
  exact LinearMap.ker_eq_bot.mp (le_antisymm (fun x hx => h x hx) bot_le)

private theorem cr7_dimension (k : Type*) (ι : Type*) (v : ι → Type*) [Field k] [Fintype ι]
    [∀ i, AddCommGroup (v i)] [∀ i, Module k (v i)] [∀ i, Module.Finite k (v i)] :
    finrank k (∀ i, v i) = ∑ i, finrank k (v i) := by
  rw [Module.finrank_pi_fintype]

private theorem cr7_bij (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Module.Finite k X] [Module.Finite k Y]
    (f : X →ₗ[k] Y) (h : finrank k X = finrank k Y)
    (hi : Function.Injective f) : Function.Surjective f :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi

set_option maxHeartbeats 21000000 in
/-- Complete acyclic unconditional proof of Leaf 5 (`seven_plane_common_row_excluded`)
    over EVERY algebraically closed field `K` (`char 0, 2, 3, p`), ZERO `pivotUnit ≤ 7` circularity. -/
theorem seven_plane_common_row_excluded [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (CR7Vec K)) (hF : finrank K F = 2)
    (s : CR7Vec K) (hs : s ≠ 0)
    (hG7 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 7)
    (hT2 : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 2)
    (hT_cr : ∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) :
    False := by
  classical
  let G : Set I := {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}
  let J : Set I := Gᶜ
  have hJ14 : Fintype.card J = 14 := by
    have hc := G.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, hl, hG7, ← Set.fintypeCard_eq_ncard Gᶜ] at hc
    dsimp only [J]
    omega
  -- §0: Coordinates `x₀ ∈ F^⊥ \ {0}`, `x_star`, `z_s`, `B_s = rowLine s`, `B₀ = {M | M *ᵥ z_s = 0}`, `pr₀`.
  have horth : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hF]
  have horth_ne : coordinateOrthogonal F ≠ ⊥ := fun h => by rw [h, finrank_bot] at horth; omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hF_eq : F = coordinateHyperplane x₀ := by
    have hle : F ≤ coordinateHyperplane x₀ := fun v hv => by
      change x₀ ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hx₀_mem v hv
    have hdim : finrank K (coordinateHyperplane x₀) = 2 := by
      have hh := finrank_coordinateHyperplane_add_one x₀ hx₀_ne; rw [Fintype.card_fin] at hh; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hF, hdim])
  obtain ⟨x_star, hx_star⟩ := exists_dotProduct_eq_one x₀ hx₀_ne
  obtain ⟨z_s, hsz⟩ := exists_dotProduct_eq_one s hs
  have hzs_ne : z_s ≠ 0 := fun h => (one_ne_zero : (1 : K) ≠ 0) (by simp [h] at hsz)
  let B_s : Submodule K (CR7Mat K) := rowLineCR7 s
  let B₀ : Submodule K (CR7Mat K) := {
    carrier := {M | M *ᵥ z_s = 0}
    zero_mem' := by simp
    add_mem' := fun h1 h2 => by
      change (_ + _) *ᵥ z_s = 0; simp only [Matrix.add_mulVec]; rw [h1, h2, add_zero]
    smul_mem' := fun c _ h => by
      change (_ • _) *ᵥ z_s = 0; simp only [Matrix.smul_mulVec]; rw [h, smul_zero] }
  let pr₀ : CR7Mat K →ₗ[K] CR7Mat K := {
    toFun := fun M => M - vecMulVec (M *ᵥ z_s) s
    map_add' := fun M₁ M₂ => by ext r c; simp [Matrix.add_mulVec, vecMulVec_apply]; ring
    map_smul' := fun a M => by ext r c; simp [Matrix.smul_mulVec, vecMulVec_apply]; ring }
  have hpr₀_B0 (M : CR7Mat K) : pr₀ M ∈ B₀ := by
    change (M - vecMulVec (M *ᵥ z_s) s) *ᵥ z_s = 0
    rw [Matrix.sub_mulVec, vecMulVec_mulVec_cr7, dotProduct_comm, hsz, one_smul, sub_self]
  have hpr₀_Bs (M : CR7Mat K) (hM : M ∈ B_s) : pr₀ M = 0 := by
    obtain ⟨q, rfl⟩ := hM
    change vecMulVec q s - vecMulVec (vecMulVec q s *ᵥ z_s) s = 0
    rw [vecMulVec_mulVec_cr7, dotProduct_comm, hsz, one_smul, sub_self]
  have hpr₀_id (M : CR7Mat K) (hM : M ∈ B₀) : pr₀ M = M := by
    change M - vecMulVec (M *ᵥ z_s) s = M
    rw [show M *ᵥ z_s = 0 from hM, show vecMulVec (0 : CR7Vec K) s = 0 from by ext r c; simp [vecMulVec], sub_zero]
  have hBs_B0_disj : B_s ⊓ B₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro M ⟨hMs, hM0⟩
    rw [← hpr₀_id M hM0, hpr₀_Bs M hMs]
  have hB0_dim : finrank K B₀ = 6 := by
    have hsup : B_s ⊔ B₀ = ⊤ := by
      rw [eq_top_iff]; intro M _
      rw [show M = vecMulVec (M *ᵥ z_s) s + pr₀ M by simp [pr₀]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨M *ᵥ z_s, rfl⟩) (Submodule.mem_sup_right (hpr₀_B0 M))
    have hs_dim := Submodule.finrank_sup_add_finrank_inf_eq B_s B₀
    rw [hsup, hBs_B0_disj, finrank_top, finrank_bot, add_zero, finrank_rowLineCR7 hs,
      Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hs_dim
    omega
  have hCold_iff (C : CR7Mat K) : C ∈ oldOutSubspace x₀ ↔ C.transpose ∈ matricesInto (S := Fin 3) F := by
    constructor
    · intro hC; apply (mem_matricesInto F _).mpr; rintro _ ⟨v, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose, hF_eq]
      change x₀ ⬝ᵥ (C *ᵥ v) = 0; rw [Matrix.dotProduct_mulVec, hC, zero_dotProduct]
    · intro hC; change x₀ ᵥ* C = 0; ext k
      have hk := (mem_matricesInto F _).mp hC ⟨Pi.single k 1, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose, hF_eq] at hk
      change x₀ ⬝ᵥ (C *ᵥ Pi.single k 1) = 0 at hk
      rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hk
      exact hk
  -- §1: Structure of `P = B_s ⊔ E` (`E = span {H}`, `H.rank = 2`, `I_pos = G`, `L / N` split)!
  let P : Submodule K (CR7Mat K) := Submodule.span K (alg.V '' G)
  let e_vec : I → CR7Mat K := fun i => pr₀ (alg.V i)
  let E : Submodule K (CR7Mat K) := Submodule.span K (e_vec '' G)
  have hE_le_B0 : E ≤ B₀ := Submodule.span_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact hpr₀_B0 _)
  have hBs_le_P : B_s ≤ P := by
    rintro _ ⟨q, rfl⟩
    have hF_ne : F ≠ ⊥ := fun h => by rw [h, finrank_bot] at hF; omega
    obtain ⟨v, hvF, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF_ne
    obtain ⟨p, hp⟩ := exists_dotProduct_eq_one v hv0
    have hrot := alg.rotate.rotate.exact_formula (vecMulVec v s) (vecMulVec q p)
    change vecMulVec q p * vecMulVec v s =
      ∑ i : I, (alg.toCoefficients.gamma (vecMulVec v s) i *
        alg.toCoefficients.alpha (vecMulVec q p) i) • alg.V i at hrot
    have hlhs : vecMulVec q p * vecMulVec v s = vecMulVec q s := by
      rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, hp, one_smul]
    rw [hlhs] at hrot
    change vecMulVec q s ∈ P
    rw [hrot]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ G
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [(Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hvF) i hi, zero_mul, zero_smul]
      exact P.zero_mem
  have hP_eq : P = B_s ⊔ E := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
      rw [show alg.V i = vecMulVec (alg.V i *ᵥ z_s) s + e_vec i by simp [e_vec, pr₀]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨alg.V i *ᵥ z_s, rfl⟩)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩))
    · refine sup_le hBs_le_P (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact P.sub_mem (Submodule.subset_span ⟨i, hi, rfl⟩) (hBs_le_P ⟨alg.V i *ᵥ z_s, rfl⟩)
  have hPE_inf : P ⊓ B₀ = E := by
    rw [hP_eq]
    apply le_antisymm
    · intro M ⟨hM1, hM0⟩
      obtain ⟨b, hb, e, he, rfl⟩ := Submodule.mem_sup.mp hM1
      have hb0 : b ∈ B₀ := by simpa using B₀.sub_mem hM0 (hE_le_B0 he)
      have hb_eq : b = 0 := (Submodule.mem_bot K).mp (by rw [← hBs_B0_disj]; exact ⟨hb, hb0⟩)
      simpa [hb_eq] using he
    · exact le_inf le_sup_right hE_le_B0
  let I_pos : Set I := {i ∈ G | ∃ v ∈ F, alg.toCoefficients.gamma (vecMulVec v s) i ≠ 0}
  have hIpos_sub : I_pos ⊆ G := fun _ hi => hi.1
  let formI : I_pos → (F →ₗ[K] K) := fun i => {
    toFun := fun v => alg.toCoefficients.gamma (vecMulVec v.1 s) i.1
    map_add' := fun v1 v2 => by
      change alg.toCoefficients.gamma (vecMulVec (v1.1 + v2.1) s) i.1 = _
      rw [add_vecMulVec, map_add, Pi.add_apply]
    map_smul' := fun c v => by
      change alg.toCoefficients.gamma (vecMulVec (c • v.1) s) i.1 = _
      rw [smul_vecMulVec_cr7, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨v₀, _, hv0_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K F) formI (fun i => by obtain ⟨v, hvF, hne⟩ := i.2.2; exact ⟨⟨v, hvF⟩, Submodule.mem_top, hne⟩)
  let U_F : Submodule K (CR7Mat K) :=
    (matricesInto (S := Fin 3) F).map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hUF6 : finrank K U_F = 6 := by
    rw [LinearEquiv.finrank_map_eq, finrank_matricesInto, Fintype.card_fin, hF]
  have hU_Ipos_eq : Submodule.span K (alg.U '' I_pos) = U_F := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
      exact ⟨(alg.U i).transpose, hi.1, Matrix.transpose_transpose _⟩
    · apply matricesColumns_le_of_le_core; intro v hv q
      obtain ⟨B, hB⟩ := exists_vecMul_eq s hs q
      have hsupp : ∀ j ∉ I_pos, alg.toCoefficients.gamma (vecMulVec v s) j = 0 := by
        intro j hj
        by_cases hjG : j ∈ G
        · by_contra hne; exact hj ⟨hjG, v, hv, hne⟩
        · exact (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hv) j hjG
      simpa only [vecMulVec_mul_cr7, hB] using alg.mul_mem_span_of_gamma_supported I_pos (vecMulVec v s) hsupp B
  let A_pos : (I_pos → K) →ₗ[K] CR7Mat K := {
    toFun := fun c => ∑ i : I_pos, (c i * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1
    map_add' := fun c1 c2 => by simp [add_mul, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      simp [Finset.smul_sum, smul_smul]; apply Finset.sum_congr rfl; intro i _; ring_nf }
  have hApos_rng : A_pos.range = U_F := by
    rw [← hU_Ipos_eq]
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
    · apply Submodule.span_le.mpr; rintro _ ⟨i, hi, rfl⟩
      let g0 := alg.toCoefficients.gamma (vecMulVec v₀.1 s) i
      have hg0 : g0 ≠ 0 := hv0_nz ⟨i, hi⟩
      refine ⟨Pi.single (M := fun _ : I_pos => K) ⟨i, hi⟩ (g0⁻¹ : K), ?_⟩
      change ∑ j : I_pos, (Pi.single (M := fun _ : I_pos => K) ⟨i, hi⟩ (g0⁻¹ : K) j * _) • alg.U j.1 = alg.U i
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp [g0, inv_mul_cancel₀ hg0]
  have hApos_ker_dim : finrank K A_pos.ker + 6 = I_pos.ncard := by
    have hrn := A_pos.finrank_range_add_finrank_ker
    rw [hApos_rng, hUF6, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at hrn
    omega
  have hE_orth_Apos (φ : CR7Mat K →ₗ[K] K) (hφBs : ∀ b ∈ B_s, φ b = 0) (v : F) :
      (∑ i : I_pos, (φ (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) = 0 := by
    have htr (A : CR7Mat K) :
        trace ((∑ i : I_pos, (φ (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) * A) = 0 := by
      have hrot := alg.rotate.rotate.exact_formula (vecMulVec v.1 s) A
      change A * vecMulVec v.1 s =
        ∑ i : I, (alg.toCoefficients.gamma (vecMulVec v.1 s) i * trace (alg.U i * A)) • alg.V i at hrot
      have hφ0 : φ (A * vecMulVec v.1 s) = 0 := hφBs _ ⟨A *ᵥ v.1, (Matrix.mul_vecMulVec A v.1 s).symm⟩
      rw [hrot, map_sum] at hφ0
      have hterm (i : I) :
          φ ((alg.toCoefficients.gamma (vecMulVec v.1 s) i * trace (alg.U i * A)) • alg.V i) =
            (φ (e_vec i) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) * trace (alg.U i * A) := by
        rw [map_smul, smul_eq_mul]
        have hVi : φ (alg.V i) = φ (e_vec i) := by
          have hsub : alg.V i - e_vec i = vecMulVec (alg.V i *ᵥ z_s) s := by simp [e_vec, pr₀]
          have h0 : φ (alg.V i - e_vec i) = 0 := hφBs _ (by rw [hsub]; exact ⟨alg.V i *ᵥ z_s, rfl⟩)
          rw [map_sub] at h0; exact sub_eq_zero.mp h0
        rw [hVi]; ring
      simp_rw [hterm] at hφ0
      rw [Finset.sum_mul, trace_sum]
      have hsum_pos :
          (∑ i : I_pos, trace (((φ (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) * A)) =
          ∑ i : I, (φ (e_vec i) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) * trace (alg.U i * A) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_pos)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : I => i ∉ I_pos),
            (φ (e_vec i) * alg.toCoefficients.gamma (vecMulVec v.1 s) i) * trace (alg.U i * A) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          by_cases hiG : i ∈ G
          · have hg0 : alg.toCoefficients.gamma (vecMulVec v.1 s) i = 0 := by
              by_contra hne; exact hi' ⟨hiG, v.1, v.2, hne⟩
            simp [hg0]
          · simp [(Coefficients.mem_supportedTests _ _ _).mp (hT_cr v.1 v.2) i hiG]
        rw [hz, add_zero]
        refine Finset.sum_bij (fun (i : I_pos) _ => i.1)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul])
      exact hsum_pos.trans hφ0
    ext r c
    simpa [trace_mul_single_one_cr7] using htr (Matrix.single c r 1)
  let E_pos : Submodule K (CR7Mat K) := Submodule.span K (e_vec '' I_pos)
  have hEpos_dim : finrank K E_pos ≤ I_pos.ncard - 6 := by
    let Wc := Classical.choose (Submodule.exists_isCompl E_pos)
    let hWc := Classical.choose_spec (Submodule.exists_isCompl E_pos)
    let projE : CR7Mat K →ₗ[K] E_pos := Submodule.projectionOnto E_pos Wc hWc
    let evE : (E_pos →ₗ[K] K) →ₗ[K] A_pos.ker := {
      toFun := fun ψ =>
        let ψ_ext : CR7Mat K →ₗ[K] K := (ψ.comp projE).comp pr₀
        ⟨fun i => ψ_ext (e_vec i.1), by
          change (∑ i : I_pos, (ψ_ext (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v₀.1 s) i.1) • alg.U i.1) = 0
          exact hE_orth_Apos ψ_ext (fun b hb => by simp [ψ_ext, hpr₀_Bs b hb]) v₀⟩
      map_add' := fun ψ1 ψ2 => by ext i; simp [LinearMap.comp_apply]
      map_smul' := fun r ψ => by ext i; simp [LinearMap.comp_apply] }
    have hinj : Function.Injective evE := by
      intro ψ1 ψ2 h; ext ⟨M, hM⟩
      have hgen (x : CR7Mat K) (hx : x ∈ E_pos) : ψ1 ⟨x, hx⟩ = ψ2 ⟨x, hx⟩ := by
        induction hx using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨i, hi, rfl⟩ := hy
            have hi' := congrFun (congrArg Subtype.val h) ⟨i, hi⟩
            dsimp only [evE, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at hi'
            have hpr : pr₀ (e_vec i) = e_vec i := hpr₀_id _ (hpr₀_B0 _)
            have hproj : projE (e_vec i) = ⟨e_vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ :=
              Submodule.projectionOnto_apply_left hWc ⟨e_vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩
            rw [hpr, hproj] at hi'
            exact hi'
        | zero => change ψ1 0 = ψ2 0; simp only [map_zero]
        | add x y hx hy ihx ihy =>
            have h1 : (⟨x + y, E_pos.add_mem hx hy⟩ : E_pos) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
            rw [h1, map_add, map_add, ihx, ihy]
        | smul c x hx ihx =>
            have h1 : (⟨c • x, E_pos.smul_mem c hx⟩ : E_pos) = c • ⟨x, hx⟩ := rfl
            rw [h1, map_smul, map_smul, ihx]
      exact hgen M hM
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_linearMap, finrank_self, mul_one] at hle; omega
  -- Prove `I_pos = G` (cannot have `I_pos.ncard = 6`, else `E_pos = ⊥`, 6 `V_i` in row line `B_s`, contradicting `≤ 4`!)
  have hIpos_le7 : I_pos.ncard ≤ 7 :=
    (Set.ncard_le_ncard hIpos_sub (Set.toFinite G)).trans (le_of_eq hG7)
  have hIpos_ge6 : 6 ≤ I_pos.ncard := by
    have hle : finrank K U_F ≤ I_pos.ncard := by
      rw [← hU_Ipos_eq]
      have h1 : Submodule.span K (alg.U '' I_pos) = Submodule.span K (Set.range fun i : I_pos => alg.U i.1) := by
        congr 1; ext M; exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
      rw [h1, ← Set.fintypeCard_eq_ncard I_pos]; exact finrank_range_le_card (R := K) _
    omega
  have hrow_cap4 (S_set : Set I) (hS : ∀ i ∈ S_set, alg.V i ∈ B_s) : S_set.ncard ≤ 4 := by
    apply alg.rotate.row_class_card_le_four_at_twenty_one (Fintype.card_fin 3) (Fintype.card_fin 3)
      (Fintype.card_fin 3) hl s hs S_set
    intro i hi
    obtain ⟨q, hq⟩ := hS i hi
    apply (mem_matricesInto (Submodule.span K {s}) _).mpr; rintro _ ⟨u, rfl⟩
    change u ᵥ* alg.V i ∈ Submodule.span K {s}
    rw [← hq]
    change u ᵥ* vecMulVec q s ∈ Submodule.span K {s}
    rw [vecMul_vecMulVec_cr7]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hIpos_eq_G : I_pos = G := by
    by_contra hne
    have h6 : I_pos.ncard = 6 := by
      have hlt : I_pos.ncard < 7 := by
        have hnd := ncard_diff_of_subset_cr7 hIpos_sub
        rw [hG7] at hnd
        have hpos : (G \ I_pos).ncard ≠ 0 := fun h0 => by
          have hem := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
          apply hne; apply Set.Subset.antisymm hIpos_sub; intro i hiG
          by_contra hi; have hm : i ∈ G \ I_pos := ⟨hiG, hi⟩; rw [hem] at hm; exact hm
        omega
      omega
    have hEpos0 : E_pos = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hle4 := hrow_cap4 I_pos (fun i hi => by
      have he0 : e_vec i = 0 := (Submodule.mem_bot K).mp (by rw [← hEpos0]; exact Submodule.subset_span ⟨i, hi, rfl⟩)
      have h1 : alg.V i = vecMulVec (alg.V i *ᵥ z_s) s := by
        have hsub : alg.V i - vecMulVec (alg.V i *ᵥ z_s) s = 0 := he0
        exact sub_eq_zero.mp hsub
      exact ⟨alg.V i *ᵥ z_s, h1.symm⟩)
    omega
  have hE_eq_Epos : E = E_pos := by dsimp only [E, E_pos]; rw [hIpos_eq_G]
  have hE_le1 : finrank K E ≤ 1 := by rw [hE_eq_Epos]; omega
  have hE_ne0 : finrank K E ≠ 0 := by
    intro h0
    have hEbot : E = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hle4 := hrow_cap4 G (fun i hi => by
      have he0 : e_vec i = 0 := (Submodule.mem_bot K).mp (by rw [← hEbot]; exact Submodule.subset_span ⟨i, hi, rfl⟩)
      exact ⟨alg.V i *ᵥ z_s, (sub_eq_zero.mp he0).symm⟩)
    rw [hG7] at hle4; omega
  have hE_eq1 : finrank K E = 1 := by omega
  have hE_ne_bot : E ≠ ⊥ := fun h => by rw [h, finrank_bot] at hE_eq1; omega
  obtain ⟨H, hHE, hH_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_ne_bot
  have hE_spanH : E = Submodule.span K {H} := eq_span_singleton_of_mem_of_finrank_eq_one hE_eq1 hHE hH_ne
  have hH_B0 : H ∈ B₀ := hE_le_B0 hHE
  -- Prove `H.rank = 2` (kill `H.rank ≤ 1` via `cr7_cross_uv_for_V_cross`, `11 + 1 + 3 = 15 > 14`)!
  have hH_rank2 : 2 ≤ H.rank := by
    by_contra hlt
    have hH1 : H.rank ≤ 1 := by omega
    obtain ⟨y₁, f₁, hHf⟩ := exists_vecMulVec_of_rank_le_one H hH1
    have hy1_ne : y₁ ≠ 0 := fun hz => hH_ne (by rw [← hHf, hz]; ext r c; simp [vecMulVec_apply])
    have hf1_ne : f₁ ≠ 0 := fun hz => hH_ne (by rw [← hHf, hz]; ext r c; simp [vecMulVec_apply])
    have hf1_zs : f₁ ⬝ᵥ z_s = 0 := by
      have h0 : vecMulVec y₁ f₁ *ᵥ z_s = 0 := hHf.symm ▸ hH_B0
      rw [vecMulVec_mulVec_cr7] at h0; exact (smul_eq_zero.mp h0).resolve_right hy1_ne
    -- Every `i ∈ G` has `alg.V i ∈ B_s ⊔ span {vecMulVec y₁ f₁} ≤ crossSubspace s y₁`!
    have hG_sub_cross : G ⊆ {i : I | alg.V i ∈ crossSubspace s y₁} := by
      intro i hiG
      have hmem : alg.V i ∈ B_s ⊔ E := hP_eq ▸ Submodule.subset_span ⟨i, hiG, rfl⟩
      obtain ⟨b, ⟨q, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hE_spanH ▸ he)
      refine ⟨c • f₁, q, ?_⟩
      rw [← hbe, ← hc, ← hHf, vecMulVec_smul_cr7, add_comm]; rfl
    have hcross_eq_G : {i : I | alg.V i ∈ crossSubspace s y₁} = G := by
      have hcap7 := alg.rotate.rotate.cross_subspace_capacity_le_seven hl s y₁ hs hy1_ne
      exact (Set.eq_of_subset_of_ncard_le hG_sub_cross (by rw [hG7]; exact hcap7) (Set.toFinite _)).symm
    -- Pick nonzero `z_zero ∈ (span {s, f₁})^\perp`: kills ALL `alg.V i` (`i ∈ G`), so `span (U '' J) = ⊤`!
    have hsp_le2 : finrank K (Submodule.span K ({s, f₁} : Set (CR7Vec K))) ≤ 2 := by
      have hr : Set.range (![s, f₁] : Fin 2 → CR7Vec K) = {s, f₁} := by ext v; simp [eq_comm, or_comm]
      rw [← hr]; exact (finrank_range_le_card (R := K) ![s, f₁]).trans (by simp)
    have horth_sf : 1 ≤ finrank K (coordinateOrthogonal (Submodule.span K ({s, f₁} : Set (CR7Vec K)))) := by
      rw [finrank_coordinateOrthogonal, Fintype.card_fin]
      exact Nat.le_sub_of_add_le' (Nat.add_le_add_right hsp_le2 1)
    have horth_sf_ne : coordinateOrthogonal (Submodule.span K ({s, f₁} : Set (CR7Vec K))) ≠ ⊥ :=
      fun h => by rw [h, finrank_bot] at horth_sf; omega
    obtain ⟨z_zero, hzz_mem, hzz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_sf_ne
    have hzz_s : s ⬝ᵥ z_zero = 0 := hzz_mem s (Submodule.subset_span (by simp))
    have hzz_f : f₁ ⬝ᵥ z_zero = 0 := hzz_mem f₁ (Submodule.subset_span (by simp))
    have hV_kill_G (i : I) (hiG : i ∈ G) : alg.V i *ᵥ z_zero = 0 := by
      have hmem : alg.V i ∈ B_s ⊔ E := hP_eq ▸ Submodule.subset_span ⟨i, hiG, rfl⟩
      obtain ⟨_, ⟨q, rfl⟩, _, he, hbe⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hE_spanH ▸ he)
      rw [← hbe, ← hc, ← hHf]
      change (vecMulVec q s + c • vecMulVec y₁ f₁) *ᵥ z_zero = 0
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_cr7, vecMulVec_mulVec_cr7,
        hzz_s, hzz_f, zero_smul, zero_smul, smul_zero, add_zero]
    -- Every `M : CR7Mat K` lies in `span (alg.U '' J)`, hence `span {alg.U j *ᵥ y₁ | j ∈ J} = ⊤` (dim 3)!
    have hU_J_top : Submodule.span K (Set.range (fun j : J => alg.U j.1 *ᵥ y₁)) = ⊤ := by
      rw [eq_top_iff]; intro w _
      obtain ⟨u_z, huz⟩ := exists_dotProduct_eq_one z_zero hzz_ne
      obtain ⟨q_y, hqy⟩ := exists_dotProduct_eq_one y₁ hy1_ne
      have hrot := alg.rotate.exact_formula (vecMulVec z_zero q_y) (vecMulVec w u_z)
      change vecMulVec w u_z * vecMulVec z_zero q_y =
        ∑ i : I, (trace (alg.V i * vecMulVec z_zero q_y) *
          trace (alg.W i * vecMulVec w u_z)) • alg.U i at hrot
      have hlhs : vecMulVec w u_z * vecMulVec z_zero q_y = vecMulVec w q_y := by
        rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, huz, one_smul]
      rw [hlhs] at hrot
      have hmul := congrArg (· *ᵥ y₁) hrot
      rw [vecMulVec_mulVec_cr7, hqy, one_smul, Matrix.sum_mulVec] at hmul
      rw [hmul]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hiG : i ∈ G
      · rw [trace_mul_vecMulVec_cr7, hV_kill_G i hiG, dotProduct_zero, zero_mul, zero_smul, Matrix.zero_mulVec]
        exact Submodule.zero_mem _
      · rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hiG⟩, rfl⟩)
    -- Also `∃ j ∈ J, s ᵥ* alg.W j ≠ 0` (since `vecMulVec x_star s ∉ supportedTests G` because `x_star ∉ F`!)
    have hW_J_pos : 1 ≤ finrank K (Submodule.span K (Set.range (fun j : J => s ᵥ* alg.W j.1))) := by
      obtain ⟨j₀, hj₀J, hj₀_tr⟩ : ∃ j₀ ∈ J, trace (alg.W j₀ * vecMulVec x_star s) ≠ 0 := by
        by_contra! hall
        have hmem : vecMulVec x_star s ∈ alg.toCoefficients.supportedTests G := by
          rw [Coefficients.mem_supportedTests]; intro j hjG; exact hall j hjG
        have hCold := (alg.seven_plane_old_output_subspace_le F x₀ hx₀_ne hx₀_mem).2 hmem
        have h0 : x₀ ᵥ* vecMulVec x_star s = 0 := hCold
        rw [vecMul_vecMulVec_cr7, dotProduct_comm, hx_star, one_smul] at h0
        exact hs h0
      have hsW_ne : s ᵥ* alg.W j₀ ≠ 0 := fun hz => hj₀_tr (by
        rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hz, zero_dotProduct])
      have hle_sp : Submodule.span K {s ᵥ* alg.W j₀} ≤
          Submodule.span K (Set.range (fun j : J => s ᵥ* alg.W j.1)) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨j₀, hj₀J⟩, rfl⟩)
      have hm := Submodule.finrank_mono hle_sp
      rwa [finrank_span_singleton hsW_ne] at hm
    have hcross_uv := cr7_cross_uv_for_V_cross alg hl s y₁ hs hy1_ne
    dsimp only at hcross_uv
    have hspW : finrank K (Submodule.span K (Set.range (fun j : ({i : I | alg.V i ∈ crossSubspace s y₁}ᶜ : Set I) => s ᵥ* alg.W j.1))) =
        finrank K (Submodule.span K (Set.range (fun j : J => s ᵥ* alg.W j.1))) := by
      have hrg : Set.range (fun j : ({i : I | alg.V i ∈ crossSubspace s y₁}ᶜ : Set I) => s ᵥ* alg.W j.1) =
          Set.range (fun j : J => s ᵥ* alg.W j.1) := by ext v; simp [hcross_eq_G, J]
      rw [hrg]
    have hspU : finrank K (Submodule.span K (Set.range (fun j : ({i : I | alg.V i ∈ crossSubspace s y₁}ᶜ : Set I) => alg.U j.1 *ᵥ y₁))) = 3 := by
      have hrg : Set.range (fun j : ({i : I | alg.V i ∈ crossSubspace s y₁}ᶜ : Set I) => alg.U j.1 *ᵥ y₁) =
          Set.range (fun j : J => alg.U j.1 *ᵥ y₁) := by ext v; simp [hcross_eq_G, J]
      have heq : Submodule.span K (Set.range (fun j : ({i : I | alg.V i ∈ crossSubspace s y₁}ᶜ : Set I) => alg.U j.1 *ᵥ y₁)) = ⊤ := by
        rw [hrg, hU_J_top]
      rw [heq, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hspW, hspU, hcross_eq_G, hG7] at hcross_uv
    omega
  -- Consequence of `H.rank ≥ 2`: for EVERY `f' ∈ coordinateHyperplane z_s` (`f' ≠ 0`), `P ⊓ rowLineCR7 f' = ⊥`!
  have hP_inf_rowLine_bot (f' : CR7Vec K) (hf'z : f' ⬝ᵥ z_s = 0) : P ⊓ rowLineCR7 f' = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro M ⟨hMP, hMf⟩
    have hM0 : M ∈ B₀ := by
      obtain ⟨q, rfl⟩ := hMf; change vecMulVec q f' *ᵥ z_s = 0
      rw [vecMulVec_mulVec_cr7, hf'z, zero_smul]
    have hME : M ∈ E := hPE_inf ▸ ⟨hMP, hM0⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hE_spanH ▸ hME)
    by_cases hc0 : c = 0
    · rw [← hc, hc0, zero_smul]
    · exfalso
      obtain ⟨q, hq⟩ := hMf
      have hM_rk1 : M.rank ≤ 1 := by rw [← hq]; exact rank_vecMulVec_le_one_cr7 q f'
      have hH_eq : H = c⁻¹ • M := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hH_rk1 : H.rank ≤ 1 := by
        rw [hH_eq]
        have hle : (c⁻¹ • M).vecMulLinear.range ≤ M.vecMulLinear.range := by
          rintro _ ⟨u, rfl⟩; exact ⟨c⁻¹ • u, by simp [Matrix.vecMulLinear_apply, Matrix.vecMul_smul, Matrix.smul_vecMul]⟩
        rw [matrix_rank_eq_finrank_rowRange] at hM_rk1 ⊢
        exact (Submodule.finrank_mono hle).trans hM_rk1
      omega
  -- Also build the `L / N` split of `G` right here (`L = {i ∈ G | e_vec i ≠ 0}`, `N = G \ L`)!
  let h_coeff : I → K := fun i =>
    if hi : i ∈ G then Classical.choose (Submodule.mem_span_singleton.mp
      (by rw [← hE_spanH]; exact Submodule.subset_span ⟨i, hi, rfl⟩)) else 0
  have he_eq_hH (i : I) (hi : i ∈ G) : e_vec i = h_coeff i • H := by
    simp only [h_coeff, dif_pos hi]
    exact (Classical.choose_spec (Submodule.mem_span_singleton.mp
      (by rw [← hE_spanH]; exact Submodule.subset_span ⟨i, hi, rfl⟩))).symm
  let L_set : Set I := {i ∈ G | h_coeff i ≠ 0}
  let N_set : Set I := G \ L_set
  have hL_sub : L_set ⊆ G := fun _ h => h.1
  have hN_sub : N_set ⊆ G := Set.diff_subset
  have hN_in_Bs (i : I) (hi : i ∈ N_set) : alg.V i ∈ B_s := by
    have hh0 : h_coeff i = 0 := by by_contra hne; exact hi.2 ⟨hi.1, hne⟩
    have he0 : e_vec i = 0 := by rw [he_eq_hH i hi.1, hh0, zero_smul]
    exact ⟨alg.V i *ᵥ z_s, (sub_eq_zero.mp he0).symm⟩
  -- Functional `φ_H : CR7Mat K →ₗ[K] K` killing `B_s` with `φ_H H = 1`!
  obtain ⟨φ_H, hφH_Bs, hφH_H⟩ : ∃ φ_H : CR7Mat K →ₗ[K] K, (∀ b ∈ B_s, φ_H b = 0) ∧ φ_H H = 1 := by
    obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl E
    let projE := Submodule.projectionOnto E Wc hWc
    -- Pick a nonzero entry `(rH, cH)` of `H` to normalize `φ_H H = 1`:
    obtain ⟨rH, cH, hrcH⟩ : ∃ rH cH : Fin 3, H rH cH ≠ 0 := by
      by_contra! hall; apply hH_ne; ext r c; exact hall r c
    let evalH : CR7Mat K →ₗ[K] K := {
      toFun := fun M => (H rH cH)⁻¹ * (projE (pr₀ M)).1 rH cH
      map_add' := fun M1 M2 => by simp [mul_add]
      map_smul' := fun r M => by simp [smul_eq_mul]; ring }
    refine ⟨evalH, fun b hb => by simp [evalH, hpr₀_Bs b hb], ?_⟩
    have hprojH : projE H = ⟨H, hHE⟩ := E.projectionOnto_apply_left hWc ⟨H, hHE⟩
    simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, hpr₀_id H hH_B0, hprojH]
    exact inv_mul_cancel₀ hrcH
  have hφH_e (i : I) (hi : i ∈ G) : φ_H (e_vec i) = h_coeff i := by
    rw [he_eq_hH i hi, map_smul, hφH_H, smul_eq_mul, mul_one]
  -- Unique kernel vector of `U_G` has exact support `L_set`, and `∃ x₁ ∈ F \ {0}` killing ALL `i ∈ L_set`!
  let U_G_map : (G → K) →ₗ[K] CR7Mat K := Fintype.linearCombination K (fun i : G => alg.U i.1)
  have hUG_rng : U_G_map.range = U_F := by
    rw [Fintype.range_linearCombination, ← hU_Ipos_eq, hIpos_eq_G]
    congr 1; ext M; exact ⟨fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
  have hUG_ker1 : finrank K U_G_map.ker = 1 := by
    have hrn := U_G_map.finrank_range_add_finrank_ker
    rw [hUG_rng, hUF6, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard, hG7] at hrn; omega
  let ker_vec (v : F) : U_G_map.ker :=
    ⟨fun i => h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1, by
      change ∑ i : G, (h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1 = 0
      have h0 := hE_orth_Apos φ_H hφH_Bs v
      have heq : (∑ i : G, (h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1) =
          ∑ i : I_pos, (φ_H (e_vec i.1) * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1) • alg.U i.1 := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, hIpos_eq_G.symm ▸ i.2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : I_pos => x.1) h))
          (fun i _ => ⟨⟨i.1, hIpos_eq_G ▸ i.2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by rw [hφH_e i.1 i.2])
      rw [heq, h0]⟩
  have hker_v0_ne : (ker_vec v₀).1 ≠ 0 := by
    intro h0
    obtain ⟨iL, hiLG, hiL_ne⟩ : ∃ i ∈ G, h_coeff i ≠ 0 := by
      by_contra! hall
      have hE0 : E = ⊥ := Submodule.span_eq_bot.mpr (by rintro _ ⟨i, hi, rfl⟩; rw [he_eq_hH i hi, hall i hi, zero_smul])
      rw [hE0, finrank_bot] at hE_eq1; omega
    have h1 := congrFun h0 ⟨iL, hiLG⟩
    exact mul_ne_zero hiL_ne (hv0_nz ⟨iL, hIpos_eq_G.symm ▸ hiLG⟩) h1
  have hUG_ker_span : U_G_map.ker = Submodule.span K {(ker_vec v₀).1} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hUG_ker1 (ker_vec v₀).2 hker_v0_ne
  -- Map `v ↦ ker_vec v` sends 2D `F` into 1D `U_G_map.ker`, so there exists nonzero `x₁ ∈ F` with `ker_vec x₁ = 0`!
  let kvMap : F →ₗ[K] U_G_map.ker := {
    toFun := ker_vec
    map_add' := fun v1 v2 => by
      apply Subtype.ext; ext i
      dsimp only [ker_vec]
      change h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec (v1.1 + v2.1) s) i.1 =
        h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec v1.1 s) i.1 +
        h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec v2.1 s) i.1
      rw [add_vecMulVec, map_add, Pi.add_apply, mul_add]
    map_smul' := fun r v => by
      apply Subtype.ext; ext i
      dsimp only [ker_vec]
      change h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec (r • v.1) s) i.1 =
        (RingHom.id K r) • (h_coeff i.1 * alg.toCoefficients.gamma (vecMulVec v.1 s) i.1)
      rw [smul_vecMulVec_cr7, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring }
  have hkv_ker_pos : 1 ≤ finrank K kvMap.ker := by
    have hrn := kvMap.finrank_range_add_finrank_ker
    have hle1 : finrank K kvMap.range ≤ 1 := (Submodule.finrank_le kvMap.range).trans (le_of_eq hUG_ker1)
    rw [hF] at hrn; omega
  have hkv_ne : kvMap.ker ≠ ⊥ := fun h => by rw [h, finrank_bot] at hkv_ker_pos; omega
  obtain ⟨x₁_sub, hx1_ker, hx1_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkv_ne
  let x₁ : CR7Vec K := x₁_sub.1
  have hx1F : x₁ ∈ F := x₁_sub.2
  have hx1_ne : x₁ ≠ 0 := fun h => hx1_ne_sub (Subtype.ext h)
  have hx1_kill_L (i : I) (hiL : i ∈ L_set) : alg.toCoefficients.gamma (vecMulVec x₁ s) i = 0 := by
    have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx1_ker)) ⟨i, hiL.1⟩
    exact (mul_eq_zero.mp h0).resolve_left hiL.2
  have hx1_kill_notN (i : I) (hiN : i ∉ N_set) : alg.toCoefficients.gamma (vecMulVec x₁ s) i = 0 := by
    by_cases hiG : i ∈ G
    · have hiL : i ∈ L_set := by by_contra hnot; exact hiN ⟨hiG, hnot⟩
      exact hx1_kill_L i hiL
    · exact (Coefficients.mem_supportedTests _ _ _).mp (hT_cr x₁ hx1F) i hiG
  -- Consequence: `B_s = span (alg.V '' N_set)`, `fixedColumnSpace x₁ ≤ span (alg.U '' N_set)`,
  -- `span (alg.U '' N_set) ⊓ span (alg.U '' L_set) = ⊥`, `U '' N_set` is linearly independent, and `N_set.ncard ∈ {3, 4}`!
  have hBs_le_VN : B_s ≤ Submodule.span K (alg.V '' N_set) := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := exists_dotProduct_eq_one x₁ hx1_ne
    have hrot := alg.rotate.rotate.exact_formula (vecMulVec x₁ s) (vecMulVec q p)
    change vecMulVec q p * vecMulVec x₁ s =
      ∑ i : I, (alg.toCoefficients.gamma (vecMulVec x₁ s) i *
        alg.toCoefficients.alpha (vecMulVec q p) i) • alg.V i at hrot
    have hlhs : vecMulVec q p * vecMulVec x₁ s = vecMulVec q s := by
      rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, hp, one_smul]
    rw [hlhs] at hrot
    change vecMulVec q s ∈ Submodule.span K (alg.V '' N_set)
    rw [hrot]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ N_set
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hx1_kill_notN i hi, zero_mul, zero_smul]; exact Submodule.zero_mem _
  have hcol_x1_le_UN : fixedColumnSpace (Q := Fin 3) x₁ ≤ Submodule.span K (alg.U '' N_set) := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨B, hB⟩ := exists_vecMul_eq s hs q
    change vecMulVec x₁ q ∈ Submodule.span K (alg.U '' N_set)
    simpa only [vecMulVec_mul_cr7, hB] using alg.mul_mem_span_of_gamma_supported N_set (vecMulVec x₁ s) hx1_kill_notN B
  have hUN_UL_disj : Submodule.span K (alg.U '' N_set) ⊓ Submodule.span K (alg.U '' L_set) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro M ⟨hMN, hML⟩
    have hM_N : M ∈ (Fintype.linearCombination K (fun i : N_set => alg.U i.1)).range := by
      rw [Fintype.range_linearCombination]
      have heq : Set.range (fun i : N_set => alg.U i.1) = alg.U '' N_set := by
        ext X; exact ⟨fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
      rwa [heq]
    have hM_L : M ∈ (Fintype.linearCombination K (fun i : L_set => alg.U i.1)).range := by
      rw [Fintype.range_linearCombination]
      have heq : Set.range (fun i : L_set => alg.U i.1) = alg.U '' L_set := by
        ext X; exact ⟨fun ⟨i, h⟩ => ⟨i.1, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
      rwa [heq]
    obtain ⟨cN, hcN⟩ := hM_N
    obtain ⟨cL, hcL⟩ := hM_L
    let cG : G → K := fun i =>
      if hiN : i.1 ∈ N_set then cN ⟨i.1, hiN⟩ else if hiL : i.1 ∈ L_set then -cL ⟨i.1, hiL⟩ else 0
    have hcG_ker : cG ∈ U_G_map.ker := by
      change ∑ i : G, cG i • alg.U i.1 = 0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : G => i.1 ∈ N_set)]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : G => i.1 ∈ N_set), cG i • alg.U i.1 = M := by
        rw [← hcN]; symm
        refine Finset.sum_bij (fun i _ => ⟨i.1, hN_sub i.2⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : G => x.1) h))
          (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp [cG, i.2])
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : G => i.1 ∉ N_set), cG i • alg.U i.1 = -M := by
        rw [← hcL, Fintype.linearCombination_apply, ← Finset.sum_neg_distrib]; symm
        refine Finset.sum_bij (fun i _ => ⟨i.1, hL_sub i.2⟩)
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hN => hN.2 i.2⟩)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : G => x.1) h))
          (fun i hi => ⟨⟨i.1, by by_contra hnot; exact (Finset.mem_filter.mp hi).2 ⟨i.2, hnot⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by have hnotN : i.1 ∉ N_set := fun hN => hN.2 i.2; simp [cG, hnotN, i.2])
      rw [h1, h2, add_neg_cancel]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by rw [← hUG_ker_span]; exact hcG_ker)
    -- For EVERY `i ∈ N_set`, `h_coeff i = 0`, so `(t • ker_vec v₀) i = 0`, hence `cN i = 0`!
    have hcN0 : ∀ i : N_set, cN i = 0 := fun i => by
      have h0 := congrFun ht ⟨i.1, hN_sub i.2⟩
      have hh0 : h_coeff i.1 = 0 := by by_contra hne; exact i.2.2 ⟨i.2.1, hne⟩
      simpa [cG, i.2, ker_vec, hh0] using h0.symm
    rw [← hcN]; change ∑ i : N_set, cN i • alg.U i.1 = 0
    exact Finset.sum_eq_zero fun i _ => by rw [hcN0 i, zero_smul]
  -- Also `U_i` (`i ∈ N_set`) are linearly independent AND independent of `span (U '' L_set)`!
  have hN_U_indep_of_rest (i₀ : I) (hi₀N : i₀ ∈ N_set) :
      alg.U i₀ ∉ Submodule.span K (alg.U '' (G \ {i₀})) := by
    intro hm
    have hM_r : alg.U i₀ ∈ (Fintype.linearCombination K (fun i : ({i : G // i.1 ≠ i₀}) => alg.U i.1.1)).range := by
      rw [Fintype.range_linearCombination]
      have heq : Set.range (fun i : ({i : G // i.1 ≠ i₀}) => alg.U i.1.1) = alg.U '' (G \ {i₀}) := by
        ext X; exact ⟨fun ⟨i, h⟩ => ⟨i.1.1, ⟨i.1.2, i.2⟩, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨⟨i, hi.1⟩, hi.2⟩, h⟩⟩
      rwa [heq]
    obtain ⟨c, hc⟩ := hM_r
    let cG : G → K := fun i => if hi : i.1 = i₀ then -1 else c ⟨i, hi⟩
    have hcG_ker : cG ∈ U_G_map.ker := by
      change ∑ i : G, cG i • alg.U i.1 = 0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨i₀, hN_sub hi₀N⟩)]
      simp only [cG, ↓reduceDIte, neg_smul, one_smul]
      have hrest : ∑ i ∈ Finset.univ.erase ⟨i₀, hN_sub hi₀N⟩,
          (if hi : i.1 = i₀ then (-1 : K) else c ⟨i, hi⟩) • alg.U i.1 = alg.U i₀ := by
        rw [← hc]; symm
        refine Finset.sum_bij (fun i _ => i.1)
          (fun i _ => Finset.mem_erase.mpr ⟨fun h => i.2 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun i hi => ⟨⟨i, fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp [i.2])
      rw [hrest, neg_add_cancel]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (by rw [← hUG_ker_span]; exact hcG_ker)
    have h0 := congrFun ht ⟨i₀, hN_sub hi₀N⟩
    have hh0 : h_coeff i₀ = 0 := by by_contra hne; exact hi₀N.2 ⟨hi₀N.1, hne⟩
    have h1 : (0 : K) = -1 := by simpa [cG, ker_vec, hh0] using h0
    exact zero_ne_one (neg_eq_zero.mp h1.symm).symm
  have hN_card_range : N_set.ncard = 3 ∨ N_set.ncard = 4 := by
    have hle4 : N_set.ncard ≤ 4 := hrow_cap4 N_set hN_in_Bs
    have hge3 : 3 ≤ N_set.ncard := by
      have hm := Submodule.finrank_mono hBs_le_VN
      rw [finrank_rowLineCR7 hs] at hm
      have hle : finrank K (Submodule.span K (alg.V '' N_set)) ≤ N_set.ncard := by
        have h1 : Submodule.span K (alg.V '' N_set) = Submodule.span K (Set.range fun i : N_set => alg.V i.1) := by
          congr 1; ext M; exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩⟩
        rw [h1, ← Set.fintypeCard_eq_ncard N_set]; exact finrank_range_le_card (R := K) _
      exact hm.trans hle
    omega
  -- §2: External rows `α` on `J` (`|J| = 14`), `Q_rep` (`dim 4`), and proof of `rk E = 10` (`finrank ker E = 4`)!
  have hα_raw_ne : ∀ j : J, x₀ ᵥ* alg.U j.1 ≠ 0 := by
    intro j hz; apply j.2; exact (hCold_iff (alg.U j.1)).mp hz
  let evalForm : J → (CR7Vec K →ₗ[K] K) := fun j => {
    toFun := fun y => (x₀ ᵥ* alg.U j.1) ⬝ᵥ y
    map_add' := fun y₁ y₂ => dotProduct_add _ y₁ y₂
    map_smul' := fun r y => dotProduct_smul r _ y }
  obtain ⟨y₀, _, hy₀_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (CR7Vec K)) evalForm (fun j => by
      obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (x₀ ᵥ* alg.U j.1) (hα_raw_ne j)
      exact ⟨y, Submodule.mem_top, by change (x₀ ᵥ* alg.U j.1) ⬝ᵥ y ≠ 0; rw [dotProduct_comm, hy]; exact one_ne_zero⟩)
  let γ : I → K := fun i => (x₀ ᵥ* alg.U i) ⬝ᵥ y₀
  have hγ_nz : ∀ j ∈ J, γ j ≠ 0 := fun j hj => hy₀_nz ⟨j, hj⟩
  let α : I → CR7Vec K := fun i => if hi : i ∈ J then (γ i)⁻¹ • (x₀ ᵥ* alg.U i) else 0
  have hα_y₀ : ∀ j ∈ J, α j ⬝ᵥ y₀ = 1 := fun j hj => by
    simp only [α, dif_pos hj, smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ (hγ_nz j hj)
  have hU_outer : ∀ j ∈ J, x₀ ᵥ* alg.U j = γ j • α j := fun j hj => by
    simp only [α, dif_pos hj, smul_smul, mul_inv_cancel₀ (hγ_nz j hj), one_smul]
  have hB9 : finrank K (sevenPlaneMapB alg J).range = 9 := alg.seven_plane_mapB_range_eq_nine F hF
  have hkerB5 : finrank K (sevenPlaneMapB alg J).ker = 5 := by
    have hrn := (sevenPlaneMapB alg J).finrank_range_add_finrank_ker
    rw [hB9, Module.finrank_fintype_fun_eq_card, hJ14] at hrn; omega
  let Q_rep : Submodule K (CR7Mat K) := {
    carrier := {C | C ∈ oldOutSubspace x₀ ∧ C *ᵥ z_s = 0}
    zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
    add_mem' := fun h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, by simp [Matrix.add_mulVec, h1.2, h2.2]⟩
    smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, by simp [Matrix.smul_mulVec, h.2]⟩ }
  obtain ⟨hCold6, hT_le_Cold⟩ := alg.seven_plane_old_output_subspace_le F x₀ hx₀_ne hx₀_mem
  have hT_eq_cr : alg.toCoefficients.supportedTests G =
      ((vecMulVecBilin K K).flip s).range ⊓ oldOutSubspace x₀ := by
    let φ : F →ₗ[K] CR7Mat K := {
      toFun := fun v => vecMulVec v.1 s
      map_add' := fun u v => add_vecMulVec u.1 v.1 s
      map_smul' := fun c v => smul_vecMulVec_cr7 c v.1 s }
    have hφ_inj : Function.Injective φ := by
      intro u v h; apply Subtype.ext
      obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by simpa [funext_iff] using hs
      ext j; exact mul_right_cancel₀ hk (congrFun (congrFun h j) k)
    have hφ_eq_T : φ.range = alg.toCoefficients.supportedTests G :=
      Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact hT_cr v.1 v.2)
        (by rw [LinearMap.finrank_range_of_inj hφ_inj, hF, hT2])
    rw [← hφ_eq_T]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; exact ⟨⟨v.1, rfl⟩, hT_le_Cold (hT_cr v.1 v.2)⟩
    · rintro _ ⟨⟨v, rfl⟩, hv_old⟩
      have hvF : v ∈ F := by
        rw [hF_eq]; change x₀ ⬝ᵥ v = 0
        have hv_old' : x₀ ᵥ* vecMulVec v s = 0 := hv_old
        have h0 := congrFun hv_old' (Classical.choose (Function.ne_iff.mp hs))
        have hne := Classical.choose_spec (Function.ne_iff.mp hs)
        rw [vecMul_vecMulVec_cr7, Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right hne
      exact ⟨⟨v, hvF⟩, rfl⟩
  have hQrep_disj : Q_rep ⊓ alg.toCoefficients.supportedTests G = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro C ⟨hCQ, hCT⟩
    rw [hT_eq_cr] at hCT; obtain ⟨⟨v, rfl⟩, _⟩ := hCT
    have hv0 : v = 0 := by
      have h : vecMulVec v s *ᵥ z_s = 0 := hCQ.2
      rw [vecMulVec_mulVec_cr7, dotProduct_comm, hsz, one_smul] at h; exact h
    simp [hv0, show vecMulVec (0 : CR7Vec K) s = 0 from by ext r c; simp [vecMulVec]]
  have hQrep_sup : Q_rep ⊔ alg.toCoefficients.supportedTests G = oldOutSubspace x₀ := by
    apply le_antisymm (sup_le (fun _ (hx : _ ∈ oldOutSubspace x₀ ∧ _) => hx.1) hT_le_Cold)
    intro C hC
    have hvF : C *ᵥ z_s ∈ F := by
      have h2 := (mem_matricesInto F _).mp ((hCold_iff C).mp hC) ⟨z_s, rfl⟩
      simpa only [Matrix.vecMulLinear_apply, vecMul_transpose] using h2
    have h1 : C - vecMulVec (C *ᵥ z_s) s ∈ Q_rep :=
      ⟨Submodule.sub_mem _ hC (hT_le_Cold (hT_cr _ hvF)),
       by rw [Matrix.sub_mulVec, vecMulVec_mulVec_cr7, dotProduct_comm, hsz, one_smul, sub_self]⟩
    rw [show C = (C - vecMulVec (C *ᵥ z_s) s) + vecMulVec (C *ᵥ z_s) s by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right (hT_cr _ hvF))
  have hQrep_dim : finrank K Q_rep = 4 := by
    have hs' := Submodule.finrank_sup_add_finrank_inf_eq Q_rep (alg.toCoefficients.supportedTests G)
    rw [hQrep_sup, hQrep_disj, finrank_bot, add_zero, hCold6, hT2] at hs'; omega
  let qRep : Q_rep →ₗ[K] (J → K) := {
    toFun := fun C j => γ j.1 * trace (alg.W j.1 * C.1)
    map_add' := fun C1 C2 => by ext j; simp [Matrix.mul_add, trace_add, mul_add]
    map_smul' := fun r C => by ext j; simp [Matrix.mul_smul, trace_smul, smul_eq_mul]; ring }
  have hqRep_inj : Function.Injective qRep := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro C hker
    have hCT : C.1 ∈ alg.toCoefficients.supportedTests G := by
      rw [Coefficients.mem_supportedTests]; intro j hjG
      exact (mul_eq_zero.mp (congrFun hker ⟨j, hjG⟩)).resolve_left (hγ_nz j hjG)
    exact Subtype.ext ((Submodule.mem_bot K).mp (by rw [← hQrep_disj]; exact ⟨C.2, hCT⟩))
  have hqRep_le_E : qRep.range ≤ (sevenPlaneExtMapE alg α J).ker := by
    rintro _ ⟨C, rfl⟩
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro y
    apply Matrix.ext_iff_trace_mul_right.mpr; intro B
    simp only [LinearMap.zero_apply, Matrix.zero_mul, trace_zero]
    have htr0 : trace (C.1 * (B * vecMulVec y x₀)) = 0 := by
      rw [← Matrix.mul_assoc, trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_vecMul, show x₀ ᵥ* C.1 = 0 from C.2.1, Matrix.zero_vecMul, zero_dotProduct]
    have hform := alg.trace_identity (vecMulVec y x₀) B C.1
    rw [Matrix.mul_assoc, htr0] at hform
    have hsumG : (∑ i : I, trace (alg.U i * vecMulVec y x₀) * trace (alg.V i * B) * trace (alg.W i * C.1)) =
        ∑ j : J, trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B) * trace (alg.W j.1 * C.1) := by
      apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
      intro i hiJ
      have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr (not_not.mp hiJ)
      rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hxU, zero_dotProduct, zero_mul, zero_mul]
    have hEeq : trace ((sevenPlaneExtMapE alg α J (qRep C)) y * B) =
        ∑ j : J, trace (alg.U j.1 * vecMulVec y x₀) * trace (alg.V j.1 * B) * trace (alg.W j.1 * C.1) := by
      simp only [sevenPlaneExtMapE, Fintype.linearCombination_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_mul, trace_sum]
      refine Finset.sum_congr (by ext; simp) fun j _ => ?_
      change trace ((qRep C j • ((α j.1 ⬝ᵥ y) • alg.V j.1)) * B) = _
      simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, qRep, LinearMap.coe_mk, AddHom.coe_mk]
      rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hU_outer j.1 j.2, smul_dotProduct, smul_eq_mul]
      ring
    rw [hEeq, ← hsumG, ← hform]
  have hkerE_le_kerB : (sevenPlaneExtMapE alg α J).ker ≤ (sevenPlaneMapB alg J).ker :=
    fun q hq => seven_plane_ext_kernel_le_B_kernel alg α J y₀ hα_y₀ hq
  -- Reusable helper: ANY subspace `S_B ≤ Mat3 K` with `finrank S_B ≤ 4` and a subspace `U_S ≤ Q_rep`
  -- such that `∀ C ∈ U_S, ∀ A, A * C ∈ P ⊔ S_B` satisfies:
  -- (a) every nonzero `C ∈ U_S` forces `3 ≤ finrank S_B` and `C.rank = 1`,
  -- (b) `finrank U_S ≤ 2`, and if `finrank U_S = 2` then `∃ f_g, U_S = F ⊗ K f_g` (`f_g ⬝ᵥ z_s = 0`).
  have hmodP_support_bound (S_B : Submodule K (CR7Mat K)) (hSB_le4 : finrank K S_B ≤ 4)
      (U_S : Submodule K (CR7Mat K)) (hUS_le_Q : U_S ≤ Q_rep)
      (hAC_in : ∀ C ∈ U_S, ∀ A : CR7Mat K, A * C ∈ P ⊔ S_B) :
      (U_S ≠ ⊥ → 3 ≤ finrank K S_B) ∧ finrank K U_S ≤ 2 ∧
        (finrank K U_S = 2 → ∃ f_g : CR7Vec K, f_g ≠ 0 ∧ f_g ⬝ᵥ z_s = 0 ∧
          ∀ v ∈ F, vecMulVec v f_g ∈ U_S) := by
    have hB0_not_le : ¬ (B₀ ≤ P ⊔ S_B) := by
      intro hle
      have hq_le : B₀.map P.mkQ ≤ S_B.map P.mkQ := by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨p, hp, sb, hsb, rfl⟩ := Submodule.mem_sup.mp (hle hb)
        have h0 : P.mkQ p = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp
        exact ⟨sb, hsb, by rw [map_add, h0, zero_add]⟩
      have hker : (P.mkQ.domRestrict B₀).ker = E.comap B₀.subtype := by
        ext ⟨b, hb⟩; simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun hP => by rw [← hPE_inf]; exact ⟨hP, hb⟩, fun hE => by rw [hP_eq]; exact Submodule.mem_sup_right hE⟩
      have hrn := (P.mkQ.domRestrict B₀).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict, hker, hB0_dim] at hrn
      have hk : finrank K (E.comap B₀.subtype) = 1 := by
        rw [← Submodule.finrank_map_subtype_eq B₀, map_comap_subtype_eq_cr7 hE_le_B0, hE_eq1]
      have h1 := (Submodule.finrank_mono hq_le).trans (Submodule.finrank_map_le P.mkQ S_B)
      omega
    have hrk1 : ∀ C ∈ U_S, C.rank ≤ 1 := by
      intro C hC; by_contra hgt
      have hCQ := hUS_le_Q hC
      have hrow_le : C.vecMulLinear.range ≤ coordinateHyperplane z_s := by
        rintro _ ⟨u, rfl⟩; change z_s ⬝ᵥ (u ᵥ* C) = 0
        rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hCQ.2, dotProduct_zero]
      have hZ0_dim : finrank K (coordinateHyperplane z_s) = 2 := by
        have hh := finrank_coordinateHyperplane_add_one z_s hzs_ne; rw [Fintype.card_fin] at hh; omega
      have hrow_eq : C.vecMulLinear.range = coordinateHyperplane z_s :=
        Submodule.eq_of_le_of_finrank_eq hrow_le
          (by have := Submodule.finrank_mono hrow_le; rw [← matrix_rank_eq_finrank_rowRange] at *; omega)
      apply hB0_not_le; intro M hM0
      have hM_rows (r : Fin 3) : M r ∈ C.vecMulLinear.range := by
        rw [hrow_eq]; change z_s ⬝ᵥ M r = 0; rw [dotProduct_comm]; exact congrFun hM0 r
      choose u hu using hM_rows
      let A : CR7Mat K := Matrix.of fun r k => u r k
      have hAC : A * C = M := by
        ext r c; simpa [A, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congrFun (hu r) c
      rw [← hAC]; exact hAC_in C hC A
    have hge3 : U_S ≠ ⊥ → 3 ≤ finrank K S_B := by
      intro hne
      obtain ⟨C, hCU, hC0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨x, f', hxf⟩ := exists_vecMulVec_of_rank_le_one C (hrk1 C hCU)
      have hx0 : x ≠ 0 := fun h => hC0 (by rw [← hxf, h]; ext r c; simp [vecMulVec_apply])
      have hf0 : f' ≠ 0 := fun h => hC0 (by rw [← hxf, h]; ext r c; simp [vecMulVec_apply])
      have hfz : f' ⬝ᵥ z_s = 0 := by
        have h := (hUS_le_Q hCU).2; rw [← hxf, vecMulVec_mulVec_cr7] at h
        exact (smul_eq_zero.mp h).resolve_right hx0
      obtain ⟨p, hp⟩ := exists_dotProduct_eq_one x hx0
      have hRf_le : rowLineCR7 f' ≤ P ⊔ S_B := by
        rintro _ ⟨q, rfl⟩
        have h1 : vecMulVec q p * C = vecMulVec q f' := by
          rw [← hxf, vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, hp, one_smul]
        change vecMulVec q f' ∈ P ⊔ S_B
        rw [← h1]; exact hAC_in C hCU (vecMulVec q p)
      have hq_le : (rowLineCR7 f').map P.mkQ ≤ S_B.map P.mkQ := by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨p0, hp0, sb, hsb, rfl⟩ := Submodule.mem_sup.mp (hRf_le hb)
        have h0 : P.mkQ p0 = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hp0
        exact ⟨sb, hsb, by rw [map_add, h0, zero_add]⟩
      have hker0 : (P.mkQ.domRestrict (rowLineCR7 f')).ker = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro ⟨b, hb⟩ hker
        have hP : b ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hker
        exact Subtype.ext ((Submodule.mem_bot K).mp (by rw [← hP_inf_rowLine_bot f' hfz]; exact ⟨hP, hb⟩))
      have hrn := (P.mkQ.domRestrict (rowLineCR7 f')).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict, hker0, finrank_bot, add_zero, finrank_rowLineCR7 hf0] at hrn
      have h1 := (Submodule.finrank_mono hq_le).trans (Submodule.finrank_map_le P.mkQ S_B)
      omega
    have hUS_le2_and_eq2 : finrank K U_S ≤ 2 ∧
        (finrank K U_S = 2 → ∃ f_g : CR7Vec K, f_g ≠ 0 ∧ f_g ⬝ᵥ z_s = 0 ∧
          ∀ v ∈ F, vecMulVec v f_g ∈ U_S) := by
      by_cases hlt2 : finrank K U_S < 2
      · exact ⟨by omega, fun h2 => by omega⟩
      · rcases rank_le_one_space_common_factor U_S hrk1 with ⟨x, hx⟩ | ⟨f_g, hf_g⟩
        · exfalso
          have hx0 : x ≠ 0 := fun hz => by
            have hb : U_S = ⊥ := eq_bot_iff.mpr fun C hC => by
              obtain ⟨y, hy⟩ := hx C hC; rw [← hy, hz]; ext r c; simp [vecMulVec_apply]
            rw [hb, finrank_bot] at hlt2; omega
          let R_g : Submodule K (CR7Vec K) := {
            carrier := {y | vecMulVec x y ∈ U_S}
            zero_mem' := by simp [show vecMulVec x (0 : CR7Vec K) = 0 from by ext r c; simp [vecMulVec]]
            add_mem' := fun h1 h2 => by change vecMulVec x (_ + _) ∈ U_S; rw [vecMulVec_add_cr7]; exact Submodule.add_mem _ h1 h2
            smul_mem' := fun c _ h => by change vecMulVec x (_ • _) ∈ U_S; rw [vecMulVec_smul_cr7]; exact Submodule.smul_mem _ c h }
          have hRg_dim : finrank K R_g = finrank K U_S := by
            let eR : R_g →ₗ[K] U_S := {
              toFun := fun y => ⟨vecMulVec x y.1, y.2⟩
              map_add' := fun y1 y2 => Subtype.ext (vecMulVec_add_cr7 x y1.1 y2.1)
              map_smul' := fun c y => Subtype.ext (vecMulVec_smul_cr7 c x y.1) }
            exact (LinearEquiv.ofBijective eR ⟨fun _ _ h => Subtype.ext (fixedColumnMap_injective hx0 (congrArg Subtype.val h)),
              fun ⟨C, hC⟩ => by obtain ⟨y, hy⟩ := hx C hC; exact ⟨⟨y, by change vecMulVec x y ∈ U_S; rwa [hy]⟩, Subtype.ext hy⟩⟩).finrank_eq
          have hRg_le : R_g ≤ coordinateHyperplane z_s := fun y hy => by
            have h := (hUS_le_Q hy).2; rw [vecMulVec_mulVec_cr7] at h
            change z_s ⬝ᵥ y = 0; rw [dotProduct_comm]; exact (smul_eq_zero.mp h).resolve_right hx0
          have hZ0_dim : finrank K (coordinateHyperplane z_s) = 2 := by
            have hh := finrank_coordinateHyperplane_add_one z_s hzs_ne; rw [Fintype.card_fin] at hh; omega
          have hRg_eq : R_g = coordinateHyperplane z_s := by
            have hU2 : 2 ≤ finrank K U_S := not_lt.mp hlt2
            exact Submodule.eq_of_le_of_finrank_eq hRg_le (by have hm := Submodule.finrank_mono hRg_le; rw [hRg_dim, hZ0_dim] at hm ⊢; omega)
          apply hB0_not_le; intro M hM0
          obtain ⟨p, hp⟩ := exists_dotProduct_eq_one x hx0
          have hM_sum : M = ∑ r : Fin 3, vecMulVec (Pi.single r 1) (M r) := by
            ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
          rw [hM_sum]; refine Submodule.sum_mem _ fun r _ => ?_
          have hMr : M r ∈ R_g := by rw [hRg_eq]; change z_s ⬝ᵥ M r = 0; rw [dotProduct_comm]; exact congrFun hM0 r
          have hAC : vecMulVec (Pi.single r 1) p * vecMulVec x (M r) = vecMulVec (Pi.single r 1) (M r) := by
            rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, hp, one_smul]
          rw [← hAC]; exact hAC_in (vecMulVec x (M r)) hMr (vecMulVec (Pi.single r 1) p)
        · have hfg0 : f_g ≠ 0 := fun hz => by
            have hb : U_S = ⊥ := eq_bot_iff.mpr fun C hC => by
              obtain ⟨x, hx⟩ := hf_g C hC; rw [← hx, hz]; ext r c; simp [vecMulVec_apply]
            rw [hb, finrank_bot] at hlt2; omega
          let L_g' : Submodule K (CR7Vec K) := {
            carrier := {v | vecMulVec v f_g ∈ U_S}
            zero_mem' := by simp [show vecMulVec (0 : CR7Vec K) f_g = 0 from by ext r c; simp [vecMulVec]]
            add_mem' := fun h1 h2 => by change vecMulVec (_ + _) f_g ∈ U_S; rw [add_vecMulVec]; exact Submodule.add_mem _ h1 h2
            smul_mem' := fun c _ h => by change vecMulVec (_ • _) f_g ∈ U_S; rw [smul_vecMulVec_cr7]; exact Submodule.smul_mem _ c h }
          have hLg'_dim : finrank K L_g' = finrank K U_S := by
            let eL : L_g' →ₗ[K] U_S := {
              toFun := fun v => ⟨vecMulVec v.1 f_g, v.2⟩
              map_add' := fun v1 v2 => Subtype.ext (add_vecMulVec v1.1 v2.1 f_g)
              map_smul' := fun c v => Subtype.ext (smul_vecMulVec_cr7 c v.1 f_g) }
            exact (LinearEquiv.ofBijective eL ⟨fun _ _ h => by
              apply Subtype.ext; obtain ⟨k, hk⟩ : ∃ k, f_g k ≠ 0 := by simpa [funext_iff] using hfg0
              ext r; exact mul_right_cancel₀ hk (congrFun (congrArg Subtype.val h |> fun m => congrFun m r) k),
              fun ⟨C, hC⟩ => by obtain ⟨v, hv⟩ := hf_g C hC; exact ⟨⟨v, by change vecMulVec v f_g ∈ U_S; rwa [hv]⟩, Subtype.ext hv⟩⟩).finrank_eq
          have hLg'_le_F : L_g' ≤ F := fun v hv => by
            have h1 := (hCold_iff (vecMulVec v f_g)).mp (hUS_le_Q hv).1
            obtain ⟨k, hk⟩ : ∃ k, f_g k ≠ 0 := by simpa [funext_iff] using hfg0
            have hm := (mem_matricesInto F _).mp h1 ⟨Pi.single k 1, rfl⟩
            rw [Matrix.vecMulLinear_apply, vecMul_transpose, Matrix.mulVec_single_one] at hm
            have hcol : (vecMulVec v f_g).col k = f_g k • v := by ext r; simp [vecMulVec_apply, mul_comm]
            rw [hcol] at hm
            have := F.smul_mem (f_g k)⁻¹ hm; rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
          have hle2 : finrank K U_S ≤ 2 := by rw [← hLg'_dim, ← hF]; exact Submodule.finrank_mono hLg'_le_F
          refine ⟨hle2, fun h2 => ?_⟩
          have hLg'_eq_F : L_g' = F := Submodule.eq_of_le_of_finrank_eq hLg'_le_F (by omega)
          have hF_ne2 : F ≠ ⊥ := fun h => by rw [h, finrank_bot] at hF; omega
          obtain ⟨v, hvF, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF_ne2
          have hfgz : f_g ⬝ᵥ z_s = 0 := by
            have hmem : vecMulVec v f_g ∈ U_S := by change v ∈ L_g'; rwa [hLg'_eq_F]
            have h := (hUS_le_Q hmem).2; rw [vecMulVec_mulVec_cr7] at h
            exact (smul_eq_zero.mp h).resolve_right hv0
          exact ⟨f_g, hfg0, hfgz, fun v hv => by change v ∈ L_g'; rwa [hLg'_eq_F]⟩
    exact ⟨hge3, hUS_le2_and_eq2⟩
  -- Step 2: Prove `finrank (sevenPlaneExtMapE alg α J).ker = 4` (kill `rk E = 9`, i.e. `ker E = ker B_J`)!
  have hkerE_eq_qRep : (sevenPlaneExtMapE alg α J).ker = qRep.range := by
    by_contra hne
    have hq4 : finrank K qRep.range = 4 := by rw [LinearMap.finrank_range_of_inj hqRep_inj, hQrep_dim]
    have hkerE5 : finrank K (sevenPlaneExtMapE alg α J).ker = 5 := by
      have h1 := Submodule.finrank_mono hqRep_le_E
      have h2 := Submodule.finrank_mono hkerE_le_kerB
      have hne4 : finrank K (sevenPlaneExtMapE alg α J).ker ≠ 4 := fun h4 =>
        hne (Submodule.eq_of_le_of_finrank_eq hqRep_le_E (by omega)).symm
      omega
    have hkerE_eq_kerB : (sevenPlaneExtMapE alg α J).ker = (sevenPlaneMapB alg J).ker :=
      Submodule.eq_of_le_of_finrank_eq hkerE_le_kerB (by omega)
    have hinv_kerB : ∀ y : CR7Vec K, ∀ q ∈ (sevenPlaneMapB alg J).ker,
        sevenPlaneDiagOp (fun j : J => α j.1) y q ∈ (sevenPlaneMapB alg J).ker := fun y q hq =>
      (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J q).mp (hkerE_eq_kerB.symm ▸ hq) y
    -- Spectral split of `ker B_J` (dim 5) along `G_idx = image α`!
    let G_dirs : Finset (CR7Vec K) := Finset.univ.image (fun j : J => α j.1)
    let G_idx := ↥G_dirs
    let dirs : G_idx → CR7Vec K := Subtype.val
    let grp : J → G_idx := fun j => ⟨α j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    let K_g : G_idx → Submodule K (sevenPlaneMapB alg J).ker := fun g => {
      carrier := {q | ∀ j : J, grp j ≠ g → q.1 j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h1 h2 j hj => by simp [h1 j hj, h2 j hj]
      smul_mem' := fun c _ h j hj => by simp [h j hj] }
    obtain ⟨G', _, dirs', K_g', proj', _, hKg'_supp, hproj'_sum, _, _⟩ :=
      seven_plane_diag_invariance_spectral_split (fun j : J => α j.1) (sevenPlaneMapB alg J).ker hinv_kerB
    have hKg_sup : (⨆ g : G_idx, K_g g) = ⊤ := by
      rw [eq_top_iff]; intro q _
      rw [← hproj'_sum q]; refine Submodule.sum_mem _ fun g' _ => ?_
      by_cases h0 : (proj' g' q : (sevenPlaneMapB alg J).ker) = 0
      · rw [h0]; exact Submodule.zero_mem _
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, ((proj' g' q : (sevenPlaneMapB alg J).ker).1 j₀) ≠ 0 := by
          by_contra! hall; apply h0; apply Subtype.ext; ext j; exact hall j
        have hdg' : α j₀.1 = dirs' g' := by by_contra hne'; exact hj₀ (hKg'_supp g' (proj' g' q) j₀ hne')
        refine Submodule.mem_iSup_of_mem (grp j₀) (fun j hj => ?_)
        exact hKg'_supp g' (proj' g' q) j (fun heq => hj (Subtype.ext (heq.trans hdg'.symm)))
    have hKg_sum5 : (∑ g : G_idx, finrank K (K_g g)) = 5 := by
      let σK : (∀ g : G_idx, K_g g) →ₗ[K] (sevenPlaneMapB alg J).ker := {
        toFun := fun x => ∑ g : G_idx, (x g : (sevenPlaneMapB alg J).ker)
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.smul_sum] }
      have hinj : Function.Injective σK := by
        refine cr7_injective K (∀ j : G_idx, K_g j) (sevenPlaneMapB alg J).ker σK ?_; intro x hx; funext g
        apply Subtype.ext; apply Subtype.ext; funext j
        by_cases hj : grp j = g
        · have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
          simp only [σK, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply] at h0
          rw [Finset.sum_eq_single g (fun h _ hne' => (x h).2 j (by rw [hj]; exact hne'.symm)) (by simp)] at h0
          exact h0
        · exact (x g).2 j hj
      have hsurj : Function.Surjective σK := by
        rw [← LinearMap.range_eq_top, ← hKg_sup]
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem g (x g).2
        · apply iSup_le; intro g v hv
          refine ⟨fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0, ?_⟩
          change ∑ h : G_idx, _ = v
          rw [Finset.sum_eq_single g (fun h _ hne' => by simp [hne']) (by simp)]; simp
      have heq := (LinearEquiv.ofBijective σK ⟨hinj, hsurj⟩).finrank_eq
      exact (cr7_dimension K G_idx (fun g => K_g g)).symm.trans (heq.trans hkerB5)
    let J_g : G_idx → Finset J := fun g => Finset.univ.filter (fun j : J => grp j = g)
    let B_g : G_idx → Submodule K (CR7Mat K) := fun g =>
      Submodule.span K (Set.range fun j : J_g g => alg.V j.1.1)
    have hBg_card_dim (g : G_idx) : (J_g g).card = finrank K (B_g g) + finrank K (K_g g) := by
      let ev : (J_g g → K) →ₗ[K] CR7Mat K := Fintype.linearCombination K (fun j : J_g g => alg.V j.1.1)
      have hrng : ev.range = B_g g := Fintype.range_linearCombination K _
      let ext0 : ev.ker →ₗ[K] K_g g := {
        toFun := fun c => ⟨⟨fun j => if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0, by
          have h0 : ∑ j : J, (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 = 0 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => j ∈ J_g g)]
            have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => j ∉ J_g g),
                (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
            rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.sum_coe_sort (J_g g) (fun j => (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1)]
            have h1 : ∑ j : J_g g, (if hj : j.1 ∈ J_g g then c.1 ⟨j.1, hj⟩ else 0) • alg.V j.1.1 =
                ∑ j : J_g g, c.1 j • alg.V j.1.1 := Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]
            rw [h1]; exact LinearMap.mem_ker.mp c.2
          rw [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply]; convert h0⟩,
          fun j hj => by simp [show j ∉ J_g g from fun hm => hj (Finset.mem_filter.mp hm).2]⟩
        map_add' := fun c1 c2 => by
          apply Subtype.ext; apply Subtype.ext; funext j
          change (if hj : j ∈ J_g g then (c1 + c2).1 ⟨j, hj⟩ else 0) =
            (if hj : j ∈ J_g g then c1.1 ⟨j, hj⟩ else 0) + (if hj : j ∈ J_g g then c2.1 ⟨j, hj⟩ else 0)
          by_cases hj : j ∈ J_g g
          · rw [dif_pos hj, dif_pos hj, dif_pos hj]; exact congrFun (Submodule.coe_add c1 c2) ⟨j, hj⟩
          · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]
        map_smul' := fun r c => by
          apply Subtype.ext; apply Subtype.ext; funext j
          change (if hj : j ∈ J_g g then (r • c).1 ⟨j, hj⟩ else 0) =
            r • (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0)
          by_cases hj : j ∈ J_g g
          · rw [dif_pos hj, dif_pos hj]; exact congrFun (Submodule.coe_smul r c) ⟨j, hj⟩
          · rw [dif_neg hj, dif_neg hj, smul_zero] }
      have hbij : Function.Bijective ext0 :=
        ⟨fun _ _ h => Subtype.ext (funext fun ⟨j, hj⟩ => by
          simpa [ext0, hj] using congrFun (congrArg (fun x : K_g g => x.1.1) h) j),
         fun q => ⟨⟨fun j => q.1.1 j.1, by
           rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
           have h0 : ∑ j : J, q.1.1 j • alg.V j.1 = 0 := by
             have hq : q.1.1 ∈ (sevenPlaneMapB alg J).ker := q.1.2
             simp only [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply] at hq
             convert hq
           rw [← h0]; symm
           rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : J => grp j = g)]
           have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g), q.1.1 j • alg.V j.1 = 0 :=
             Finset.sum_eq_zero fun j hj => by rw [q.2 j (Finset.mem_filter.mp hj).2, zero_smul]
           rw [h2, add_zero]
           have hfilt : Finset.univ.filter (fun j : J => grp j = g) = J_g g := rfl
           rw [hfilt]; exact (Finset.sum_coe_sort (J_g g) (fun j => q.1.1 j • alg.V j.1)).symm⟩,
           by apply Subtype.ext; apply Subtype.ext; funext j
              dsimp only [ext0, LinearMap.coe_mk, AddHom.coe_mk]
              by_cases hj : j ∈ J_g g
              · rw [dif_pos hj]
              · have hne' : grp j ≠ g := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
                rw [dif_neg hj, q.2 j hne']⟩⟩
      have hrn := ev.finrank_range_add_finrank_ker
      rw [hrng, (LinearEquiv.ofBijective ext0 hbij).finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn; omega
    have hBg_sum9 : (∑ g : G_idx, finrank K (B_g g)) = 9 := by
      have hsum_card : (∑ g : G_idx, (J_g g).card) = 14 := by have h := sum_card_fiber_eq_card_cr7 grp; rwa [hJ14] at h
      have hadd : (∑ g : G_idx, (J_g g).card) = (∑ g : G_idx, finrank K (B_g g)) + (∑ g : G_idx, finrank K (K_g g)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => hBg_card_dim g
      rw [hsum_card, hKg_sum5] at hadd; omega
    have hBg_sup : (⨆ g : G_idx, B_g g) = ⊤ := by
      have htop : (sevenPlaneMapB alg J).range = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin]; norm_num)
      rw [← htop]; apply le_antisymm (le_top.trans (by rw [htop]))
      rintro _ ⟨c, rfl⟩; rw [sevenPlaneMapB, Fintype.linearCombination_apply]
      refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (grp j)
        (Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, rfl⟩))
    obtain ⟨P_g, hPg_mem, hPg_sum, hPg_self, hPg_orth⟩ :=
      exists_direct_sum_projections_cr7 B_g hBg_sup (by rw [hBg_sum9, Module.finrank_matrix, Fintype.card_fin]; norm_num)
    let L_g : G_idx → (CR7Vec K →ₗ[K] CR7Mat K) := fun g => {
      toFun := fun f => ∑ j : J_g g, (γ j.1.1 * trace (alg.W j.1.1 * vecMulVec x_star f)) • alg.V j.1.1
      map_add' := fun f1 f2 => by
        simp only [vecMulVec_add_cr7, Matrix.mul_add, trace_add, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [vecMulVec_smul_cr7, Matrix.mul_smul, trace_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl; intro j _; congr 1; ring }
    have hPg_outer (g : G_idx) (y f : CR7Vec K) : P_g g (vecMulVec y f) = (dirs g ⬝ᵥ y) • L_g g f := by
      have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_star f) (vecMulVec y x₀)
      change vecMulVec y x₀ * vecMulVec x_star f =
        ∑ i : I, (trace (alg.W i * vecMulVec x_star f) * trace (alg.U i * vecMulVec y x₀)) • alg.V i at hrot
      have hlhs : vecMulVec y x₀ * vecMulVec x_star f = vecMulVec y f := by
        rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, dotProduct_comm, hx_star, one_smul]
      rw [hlhs] at hrot
      have h1 := congrArg (P_g g) hrot; rw [map_sum] at h1; rw [h1]
      have hsumJ : (∑ i : I, P_g g ((trace (alg.W i * vecMulVec x_star f) *
          trace (alg.U i * vecMulVec y x₀)) • alg.V i)) =
          ∑ j : J, P_g g ((trace (alg.W j.1 * vecMulVec x_star f) *
            trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) := by
        apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
        intro i hiJ
        have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr (not_not.mp hiJ)
        have htrU : trace (alg.U i * vecMulVec y x₀) = 0 := by
          rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hxU, zero_dotProduct]
        rw [htrU, mul_zero, zero_smul, map_zero]
      rw [hsumJ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp j = g)]
      have hnotg : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g),
          P_g g ((trace (alg.W j.1 * vecMulVec x_star f) *
            trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hmem : alg.V j.1 ∈ B_g (grp j) :=
            Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, rfl⟩
          rw [map_smul, hPg_orth g (grp j) (Ne.symm (Finset.mem_filter.mp hj).2) _ hmem, smul_zero]
      rw [hnotg, add_zero]
      change (∑ j ∈ J_g g, P_g g ((trace (alg.W j.1 * vecMulVec x_star f) *
        trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1)) = _
      rw [← Finset.sum_coe_sort (J_g g)]
      simp only [L_g, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have htrU : trace (alg.U j.1.1 * vecMulVec y x₀) = γ j.1.1 * (dirs g ⬝ᵥ y) := by
        rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hU_outer j.1.1 j.1.2,
          show α j.1.1 = dirs g from congrArg Subtype.val (Finset.mem_filter.mp j.2).2,
          smul_dotProduct, smul_eq_mul, dotProduct_comm]
      rw [map_smul, hPg_self g _ (Submodule.subset_span ⟨j, rfl⟩), htrU, smul_smul]
      congr 1; ring
    have hLg_rng (g : G_idx) : (L_g g).range = B_g g := by
      apply le_antisymm
      · rintro _ ⟨f, rfl⟩; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · intro b hb
        have hb_eq : b = ∑ r : Fin 3, ∑ c : Fin 3, b r c • vecMulVec (Pi.single r 1) (Pi.single c 1) := by
          ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
        rw [← hPg_self g b hb, hb_eq, map_sum]
        refine Submodule.sum_mem _ fun r _ => by
          rw [map_sum]; refine Submodule.sum_mem _ fun c _ => by
            rw [map_smul, hPg_outer]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨Pi.single c 1, rfl⟩)
    have hr_le3 (g : G_idx) : finrank K (B_g g) ≤ 3 := by
      rw [← hLg_rng g]; have h := (L_g g).finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
    -- Group old-output space `U_g g := {C ∈ Q_rep | ∀ j, grp j ≠ g → trace(W j * C) = 0}`!
    let U_g (g : G_idx) : Submodule K (CR7Mat K) := {
      carrier := {C | C ∈ Q_rep ∧ ∀ j : J, grp j ≠ g → trace (alg.W j.1 * C) = 0}
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => by simp⟩
      add_mem' := fun h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, fun j hj => by rw [Matrix.mul_add, trace_add, h1.2 j hj, h2.2 j hj, add_zero]⟩
      smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, fun j hj => by rw [Matrix.mul_smul, trace_smul, h.2 j hj, smul_zero]⟩ }
    have hUg_dim_ge (g : G_idx) : finrank K (K_g g) - 1 ≤ finrank K (U_g g) := by
      have hsub_le : (K_g g).map (sevenPlaneMapB alg J).ker.subtype ⊓ qRep.range ≤
          Submodule.map qRep ((U_g g).comap Q_rep.subtype) := by
        rintro _ ⟨⟨q, hqK, rfl⟩, ⟨C, hCeq⟩⟩
        refine ⟨C, ?_, hCeq⟩
        refine ⟨C.2, fun j hj => ?_⟩
        have h0 : qRep C j = 0 := by rw [hCeq]; exact hqK j hj
        exact (mul_eq_zero.mp h0).resolve_left (hγ_nz j.1 j.2)
      have hinf := Submodule.finrank_sup_add_finrank_inf_eq
        ((K_g g).map (sevenPlaneMapB alg J).ker.subtype) qRep.range
      have hsup_le5 : finrank K (((K_g g).map (sevenPlaneMapB alg J).ker.subtype ⊔ qRep.range : Submodule K (J → K))) ≤ 5 := by
        have hle : ((K_g g).map (sevenPlaneMapB alg J).ker.subtype) ⊔ qRep.range ≤ (sevenPlaneMapB alg J).ker :=
          sup_le (Submodule.map_subtype_le _ _) (hqRep_le_E.trans hkerE_le_kerB)
        exact (Submodule.finrank_mono hle).trans (le_of_eq hkerB5)
      have h1 := Submodule.finrank_mono hsub_le
      rw [Submodule.finrank_map_subtype_eq, hq4] at hinf
      have h2 : finrank K (((U_g g).comap Q_rep.subtype).map qRep) = finrank K (U_g g) := by
        have hfeq : finrank K (((U_g g).comap Q_rep.subtype).map qRep) = finrank K ((U_g g).comap Q_rep.subtype) := by
          let e1 : ((U_g g).comap Q_rep.subtype) →ₗ[K] (((U_g g).comap Q_rep.subtype).map qRep) :=
            (qRep.domRestrict _).codRestrict _ (fun x => ⟨x.1, x.2, rfl⟩)
          have hbij1 : Function.Bijective e1 :=
            ⟨fun _ _ h => Subtype.ext (hqRep_inj (congrArg Subtype.val h)), fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
          exact (LinearEquiv.ofBijective e1 hbij1).finrank_eq.symm
        rw [hfeq,
          ← Submodule.finrank_map_subtype_eq Q_rep, map_comap_subtype_eq_cr7 (fun _ (h : _ ∈ Q_rep ∧ _) => h.1)]
      rw [h2] at h1; omega
    have hUg_AC (g : G_idx) (C : CR7Mat K) (hC : C ∈ U_g g) (A : CR7Mat K) : A * C ∈ P ⊔ B_g g := by
      have hrot := alg.rotate.rotate.exact_formula C A
      change A * C = ∑ i : I, (trace (alg.W i * C) * trace (alg.U i * A)) • alg.V i at hrot
      rw [hrot]; refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hiG : i ∈ G
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiG, rfl⟩))
      · by_cases hgr : grp ⟨i, hiG⟩ = g
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩⟩, rfl⟩))
        · rw [hC.2 ⟨i, hiG⟩ hgr, zero_mul, zero_smul]; exact Submodule.zero_mem _
    -- First kill `r_g g = 3` (ACYCLIC via `plane_card_le_eight_unconditional` + `eight_plane_common_row_excluded` on `alg.rotate`!)
    have hr_lt3 (g : G_idx) : finrank K (B_g g) ≤ 2 := by
      by_contra hgt
      have hr3 : finrank K (B_g g) = 3 := by have := hr_le3 g; omega
      have hLg_inj : Function.Injective (L_g g) := by
        have h := (L_g g).finrank_range_add_finrank_ker
        rw [hLg_rng g, hr3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      -- `P_g g M = L_g g (dirs g ᵥ* M)`, so every `j ∈ J \ J_g g` has `dirs g ᵥ* alg.V j = 0`!
      have hPg_eq_L (M : CR7Mat K) : P_g g M = L_g g (dirs g ᵥ* M) := by
        have hM : M = ∑ r : Fin 3, vecMulVec (Pi.single r 1) (M r) := by
          ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
        conv_lhs => rw [hM, map_sum]
        have hsum : (∑ r : Fin 3, P_g g (vecMulVec (Pi.single r 1) (M r))) =
            L_g g (∑ r : Fin 3, dirs g r • M r) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun r _ => by
            rw [hPg_outer, dotProduct_single, mul_one, map_smul]
        rw [hsum]; congr 1; try (ext c; simp [Matrix.vecMul, dotProduct, Finset.sum_apply])
      have hdg_ne : dirs g ≠ 0 := fun hz => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2
        dsimp only [dirs] at hz
        have h1 := hα_y₀ j.1 j.2; rw [hj, hz, zero_dotProduct] at h1; exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
      let F_B : Submodule K (CR7Vec K) := coordinateHyperplane (dirs g)
      have hFB2 : finrank K F_B = 2 := by
        have hh := finrank_coordinateHyperplane_add_one (dirs g) hdg_ne
        rw [Fintype.card_fin] at hh; change finrank K F_B + 1 = 3 at hh; omega
      let G_B : Set I := {i : I | (alg.rotate.U i).transpose ∈ matricesInto (S := Fin 3) F_B}
      let S_out : Set I := {i : I | ∃ hi : i ∈ J, grp ⟨i, hi⟩ ≠ g}
      have hSout_sub : S_out ⊆ G_B := by
        rintro i ⟨hiJ, hne'⟩
        have hPg0 : P_g g (alg.V i) = 0 :=
          hPg_orth g (grp ⟨i, hiJ⟩) hne'.symm _
            (Submodule.subset_span ⟨⟨⟨i, hiJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
        rw [hPg_eq_L] at hPg0
        have hdv0 : dirs g ᵥ* alg.V i = 0 := hLg_inj (hPg0.trans (map_zero (L_g g)).symm)
        apply (mem_matricesInto F_B _).mpr; rintro _ ⟨v, rfl⟩
        rw [Matrix.vecMulLinear_apply, vecMul_transpose]
        change dirs g ⬝ᵥ (alg.V i *ᵥ v) = 0; rw [Matrix.dotProduct_mulVec, hdv0, zero_dotProduct]
      have hSout_card : S_out.ncard = 14 - (J_g g).card := by
        have hadd := card_filter_add_card_filter_not_cr7 (fun j : J => grp j = g)
        rw [hJ14] at hadd
        have heq : S_out = Subtype.val '' ((Finset.univ.filter (fun j : J => ¬ grp j = g) : Finset J) : Set J) := by
          ext i; simp [S_out]
        rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]; dsimp only [J_g]; omega
      have hGB_le8 := alg.rotate.plane_card_le_eight_unconditional hl F_B hFB2
      have hSout_leGB := Set.ncard_le_ncard hSout_sub (Set.toFinite G_B)
      -- So `6 ≤ (J_g g).card`! If `7 ≤ (J_g g).card`, `d_g g ≥ 4`, `finrank U_g g ≥ 3 > 2`, contradiction!
      have hUg_le2 := (hmodP_support_bound (B_g g) (by omega) (U_g g) (fun _ h => h.1) (hUg_AC g)).2.1
      have hJg_ge6 : 6 ≤ (J_g g).card := by
        have h14 : 14 - (J_g g).card ≤ 8 := by rw [← hSout_card]; exact hSout_leGB.trans hGB_le8
        omega
      have hJg6 : (J_g g).card = 6 := by
        have := hBg_card_dim g; have := hUg_dim_ge g; omega
      have hSout8 : S_out.ncard = 8 := by rw [hSout_card, hJg6]
      have hGB8 : G_B.ncard = 8 := le_antisymm hGB_le8 (by rw [← hSout8]; exact hSout_leGB)
      have hGB_eq_Sout : G_B = S_out :=
        (Set.eq_of_subset_of_ncard_le hSout_sub (by rw [hGB8, hSout8]) (Set.toFinite G_B)).symm
      -- Every `y ∈ F_B` gives `vecMulVec y x₀ ∈ (alg.rotate).toCoefficients.supportedTests G_B`!
      have hTB2 : finrank K (alg.rotate.toCoefficients.supportedTests G_B) = 2 :=
        alg.rotate.eight_plane_supported_tests_dimension_two hl F_B hFB2 G_B hGB8 (fun _ hi => hi)
      have hTB_cr : ∀ y ∈ F_B, vecMulVec y x₀ ∈ alg.rotate.toCoefficients.supportedTests G_B := by
        intro y hyFB
        rw [Coefficients.mem_supportedTests]; intro i hiGB
        change trace (alg.U i * vecMulVec y x₀) = 0
        rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec]
        by_cases hiG : i ∈ G
        · rw [(hCold_iff (alg.U i)).mpr hiG, zero_dotProduct]
        · have hgr : grp ⟨i, hiG⟩ = g := by
            by_contra hne'; exact hiGB (hGB_eq_Sout.symm ▸ ⟨hiG, hne'⟩)
          rw [hU_outer i hiG, show α i = dirs g from congrArg Subtype.val hgr, smul_dotProduct,
            show dirs g ⬝ᵥ y = 0 from hyFB, smul_zero]
      exact eight_plane_common_row_excluded alg.rotate hl F_B hFB2 x₀ hx₀_ne hGB8 hTB2 hTB_cr
    -- Now `∀ g, r_g g ≤ 2` ⇒ `U_g g = ⊥` ⇒ `d_g g ≤ 1` for EVERY `g`!
    have hd_le1 (g : G_idx) : finrank K (K_g g) ≤ 1 := by
      have hUbot : U_g g = ⊥ := by
        by_contra hne'
        have h3 := (hmodP_support_bound (B_g g) (by have := hr_lt3 g; omega) (U_g g) (fun _ h => h.1) (hUg_AC g)).1 hne'
        have := hr_lt3 g; omega
      have hge := hUg_dim_ge g; rw [hUbot, finrank_bot] at hge; omega
    -- Every group with `d_g g = 1` has `r_g g = 2` (cannot have `r_g = 0` since `V j ≠ 0`, nor `r_g = 1` by 2-label shear!)
    have hd1_forces_r2 (g : G_idx) (hd1 : finrank K (K_g g) = 1) : finrank K (B_g g) = 2 := by
      have hr_pos : 1 ≤ finrank K (B_g g) := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp g.2
        have hm := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Subtype.ext hj⟩⟩, rfl⟩ : alg.V j.1 ∈ B_g g))
        rwa [finrank_span_singleton (V_ne_zero_of_len21_cr7 alg hl j.1)] at hm
      by_contra hne2
      have hr1 : finrank K (B_g g) = 1 := by have := hr_lt3 g; omega
      have hcard2 : (J_g g).card = 2 := by have := hBg_card_dim g; omega
      obtain ⟨j₁, j₂, hj12, hJg_eq⟩ := Finset.card_eq_two.mp hcard2
      have hj1_in : j₁ ∈ J_g g := by rw [hJg_eq]; simp
      have hj2_in : j₂ ∈ J_g g := by rw [hJg_eq]; simp
      have hBg_sp : B_g g = Submodule.span K {alg.V j₁.1} :=
        eq_span_singleton_of_mem_of_finrank_eq_one hr1
          (Submodule.subset_span ⟨⟨j₁, hj1_in⟩, rfl⟩) (V_ne_zero_of_len21_cr7 alg hl j₁.1)
      obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp
        (by rw [← hBg_sp]; exact (Submodule.subset_span ⟨⟨j₂, hj2_in⟩, rfl⟩ : alg.V j₂.1 ∈ B_g g))
      have hα1 : α j₁.1 = dirs g := congrArg Subtype.val (Finset.mem_filter.mp hj1_in).2
      have hα2 : α j₂.1 = dirs g := congrArg Subtype.val (Finset.mem_filter.mp hj2_in).2
      exact cr7_shear_same_alpha_prop_V_contradiction alg hl F hF x₀ hF_eq s hs hG7 hT_cr
        j₁.1 j₂.1 (fun h => hj12 (Subtype.ext h)) j₁.2 j₂.2 (-(γ j₂.1 * (γ j₁.1)⁻¹)) lam
        (by rw [hU_outer j₁.1 j₁.2, hU_outer j₂.1 j₂.2, hα1, hα2, smul_smul, ← add_smul]
            have h0 : γ j₂.1 + -(γ j₂.1 * (γ j₁.1)⁻¹) * γ j₁.1 = 0 := by field_simp [hγ_nz j₁.1 j₁.2]; ring
            rw [h0, zero_smul]) hlam.symm
    -- Finally `5` groups with `d_g g = 1` each have `r_g g = 2` → `10 ≤ ∑ r_g g = 9`, contradiction!
    let act := Finset.univ.filter (fun g : G_idx => finrank K (K_g g) = 1)
    have hact5 : act.card = 5 := by
      have h1 : (∑ g ∈ act, 1) = 5 := by
        rw [← hKg_sum5, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => finrank K (K_g g) = 1)]
        have hz : ∑ g ∈ Finset.univ.filter (fun g => ¬ finrank K (K_g g) = 1), finrank K (K_g g) = 0 :=
          Finset.sum_eq_zero fun g hg => by have := hd_le1 g; have := (Finset.mem_filter.mp hg).2; omega
        rw [hz, add_zero]; exact Finset.sum_congr rfl fun g hg => (Finset.mem_filter.mp hg).2.symm
      simpa using h1
    have h10_le9 : 10 ≤ ∑ g : G_idx, finrank K (B_g g) := by
      calc 10 = ∑ _g ∈ act, 2 := by simp [hact5]
        _ = ∑ g ∈ act, finrank K (B_g g) := Finset.sum_congr rfl fun g hg => (hd1_forces_r2 g (Finset.mem_filter.mp hg).2).symm
        _ ≤ ∑ g : G_idx, finrank K (B_g g) := Finset.sum_le_sum_of_subset (Finset.subset_univ act)
    omega
  -- §3: Exclude `sevenPlaneDiagOp`-invariance of `Q_sub := qRep.range` (`W59.seven_plane_common_input_invariant_impossible`)!
  let Q_sub : Submodule K (J → K) := qRep.range
  have hQ4 : finrank K Q_sub = 4 := by rw [LinearMap.finrank_range_of_inj hqRep_inj, hQrep_dim]
  have hQ_le_kerB : Q_sub ≤ (sevenPlaneMapB alg J).ker := hqRep_le_E.trans hkerE_le_kerB
  have hnot_inv_Q : ¬ (∀ y : CR7Vec K, ∀ q ∈ Q_sub, sevenPlaneDiagOp (fun j : J => α j.1) y q ∈ Q_sub) := by
    intro hinvQ
    let G_dirs : Finset (CR7Vec K) := Finset.univ.image (fun j : J => α j.1)
    let G_idx := ↥G_dirs
    let dirs : G_idx → CR7Vec K := Subtype.val
    let grp : J → G_idx := fun j => ⟨α j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    let Q_g : G_idx → Submodule K Q_sub := fun g => {
      carrier := {q | ∀ j : J, grp j ≠ g → q.1 j = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun h1 h2 j hj => by simp [h1 j hj, h2 j hj]
      smul_mem' := fun c _ h j hj => by simp [h j hj] }
    obtain ⟨G', _, dirs', Q_g', proj', _, hQg'_supp, hproj'_sum, _, _⟩ :=
      seven_plane_diag_invariance_spectral_split (fun j : J => α j.1) Q_sub hinvQ
    have hQg_sup : (⨆ g : G_idx, Q_g g) = ⊤ := by
      rw [eq_top_iff]; intro q _
      rw [← hproj'_sum q]; refine Submodule.sum_mem _ fun g' _ => ?_
      by_cases h0 : (proj' g' q : Q_sub) = 0
      · rw [h0]; exact Submodule.zero_mem _
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, ((proj' g' q : Q_sub).1 j₀) ≠ 0 := by
          by_contra! hall; apply h0; apply Subtype.ext; ext j; exact hall j
        have hdg' : α j₀.1 = dirs' g' := by by_contra hne'; exact hj₀ (hQg'_supp g' (proj' g' q) j₀ hne')
        refine Submodule.mem_iSup_of_mem (grp j₀) (fun j hj => ?_)
        exact hQg'_supp g' (proj' g' q) j (fun heq => hj (Subtype.ext (heq.trans hdg'.symm)))
    have hQg_sum4 : (∑ g : G_idx, finrank K (Q_g g)) = 4 := by
      let σQ : (∀ g : G_idx, Q_g g) →ₗ[K] Q_sub := {
        toFun := fun x => ∑ g : G_idx, (x g : Q_sub)
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.smul_sum] }
      have hinj : Function.Injective σQ := by
        refine cr7_injective K (∀ j : G_idx, Q_g j) Q_sub σQ ?_; intro x hx; funext g
        apply Subtype.ext; apply Subtype.ext; funext j
        by_cases hj : grp j = g
        · have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
          simp only [σQ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply] at h0
          rw [Finset.sum_eq_single g (fun h _ hne' => (x h).2 j (by rw [hj]; exact hne'.symm)) (by simp)] at h0
          exact h0
        · exact (x g).2 j hj
      have hsurj : Function.Surjective σQ := by
        rw [← LinearMap.range_eq_top, ← hQg_sup]
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem g (x g).2
        · apply iSup_le; intro g v hv
          refine ⟨fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0, ?_⟩
          change ∑ h : G_idx, _ = v
          rw [Finset.sum_eq_single g (fun h _ hne' => by simp [hne']) (by simp)]; simp
      have heq := (LinearEquiv.ofBijective σQ ⟨hinj, hsurj⟩).finrank_eq
      exact (cr7_dimension K G_idx (fun g => Q_g g)).symm.trans (heq.trans hQ4)
    let J_g : G_idx → Finset J := fun g => Finset.univ.filter (fun j : J => grp j = g)
    let B_g : G_idx → Submodule K (CR7Mat K) := fun g =>
      Submodule.span K (Set.range fun j : J_g g => alg.V j.1.1)
    -- For EVERY `g`, every `B`-relation supported in `J_g g` lies in `ker E = Q_sub`, hence in `Q_g g`!
    -- Therefore `(J_g g).card = finrank (B_g g) + finrank (Q_g g)`, so `∑ finrank (B_g g) = 14 - 4 = 10`!
    have hBg_card_dim (g : G_idx) : (J_g g).card = finrank K (B_g g) + finrank K (Q_g g) := by
      let ev : (J_g g → K) →ₗ[K] CR7Mat K := Fintype.linearCombination K (fun j : J_g g => alg.V j.1.1)
      have hrng : ev.range = B_g g := Fintype.range_linearCombination K _
      let ext0 : ev.ker →ₗ[K] Q_g g := {
        toFun := fun c => ⟨⟨fun j => if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0, by
          change (fun j => if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0) ∈ qRep.range
          rw [← hkerE_eq_qRep, seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker]
          intro y; rw [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply]
          dsimp only [sevenPlaneDiagOp, LinearMap.coe_mk, AddHom.coe_mk]
          have h0 : ∑ j : J, ((α j.1 ⬝ᵥ y) * (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0)) • alg.V j.1 = 0 := by
            trans (∑ j ∈ J_g g, ((α j.1 ⬝ᵥ y) * (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0)) • alg.V j.1)
            · symm; exact Finset.sum_subset (Finset.subset_univ (J_g g)) fun j _ hj => by simp [hj]
            rw [← Finset.sum_coe_sort (J_g g) (fun j => ((α j.1 ⬝ᵥ y) * (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0)) • alg.V j.1)]
            have h1 : ∑ j : J_g g, ((α j.1.1 ⬝ᵥ y) * (if hj : j.1 ∈ J_g g then c.1 ⟨j.1, hj⟩ else 0)) • alg.V j.1.1 =
                (dirs g ⬝ᵥ y) • ∑ j : J_g g, c.1 j • alg.V j.1.1 := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [dif_pos j.2, show α j.1.1 = dirs g from congrArg Subtype.val (Finset.mem_filter.mp j.2).2, smul_smul]
            have hc : (∑ j : J_g g, c.1 j • alg.V j.1.1) = 0 := by
              have hc2 := LinearMap.mem_ker.mp c.2
              dsimp only [ev] at hc2
              rw [Fintype.linearCombination_apply] at hc2
              exact hc2
            rw [h1, hc, smul_zero]
          convert h0⟩,
          fun j hj => by simp [show j ∉ J_g g from fun hm => hj (Finset.mem_filter.mp hm).2]⟩
        map_add' := fun c1 c2 => by
          apply Subtype.ext; apply Subtype.ext; funext j
          change (if hj : j ∈ J_g g then (c1 + c2).1 ⟨j, hj⟩ else 0) =
            (if hj : j ∈ J_g g then c1.1 ⟨j, hj⟩ else 0) + (if hj : j ∈ J_g g then c2.1 ⟨j, hj⟩ else 0)
          by_cases hj : j ∈ J_g g
          · rw [dif_pos hj, dif_pos hj, dif_pos hj]; exact congrFun (Submodule.coe_add c1 c2) ⟨j, hj⟩
          · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]
        map_smul' := fun r c => by
          apply Subtype.ext; apply Subtype.ext; funext j
          change (if hj : j ∈ J_g g then (r • c).1 ⟨j, hj⟩ else 0) =
            r • (if hj : j ∈ J_g g then c.1 ⟨j, hj⟩ else 0)
          by_cases hj : j ∈ J_g g
          · rw [dif_pos hj, dif_pos hj]; exact congrFun (Submodule.coe_smul r c) ⟨j, hj⟩
          · rw [dif_neg hj, dif_neg hj, smul_zero] }
      have hbij : Function.Bijective ext0 :=
        ⟨fun _ _ h => Subtype.ext (funext fun ⟨j, hj⟩ => by
          simpa [ext0, hj] using congrFun (congrArg (fun x : Q_g g => x.1.1) h) j),
         fun q => ⟨⟨fun j => q.1.1 j.1, by
           rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
           have h0 : ∑ j : J, q.1.1 j • alg.V j.1 = 0 := by
             have hq := hQ_le_kerB q.1.2
             simp only [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply] at hq
             convert hq
           rw [← h0]; symm
           rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : J => grp j = g)]
           have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp j = g), q.1.1 j • alg.V j.1 = 0 :=
             Finset.sum_eq_zero fun j hj => by rw [q.2 j (Finset.mem_filter.mp hj).2, zero_smul]
           rw [h2, add_zero]
           have hfilt : Finset.univ.filter (fun j : J => grp j = g) = J_g g := rfl
           rw [hfilt]; exact (Finset.sum_coe_sort (J_g g) (fun j => q.1.1 j • alg.V j.1)).symm⟩,
           by apply Subtype.ext; apply Subtype.ext; funext j
              dsimp only [ext0, LinearMap.coe_mk, AddHom.coe_mk]
              by_cases hj : j ∈ J_g g
              · rw [dif_pos hj]
              · have hne' : grp j ≠ g := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
                rw [dif_neg hj, q.2 j hne']⟩⟩
      have hrn := ev.finrank_range_add_finrank_ker
      rw [hrng, (LinearEquiv.ofBijective ext0 hbij).finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn; omega
    have hBg_sum10 : (∑ g : G_idx, finrank K (B_g g)) = 10 := by
      have hsum_card : (∑ g : G_idx, (J_g g).card) = 14 := by have h := sum_card_fiber_eq_card_cr7 grp; rwa [hJ14] at h
      have hadd : (∑ g : G_idx, (J_g g).card) = (∑ g : G_idx, finrank K (B_g g)) + (∑ g : G_idx, finrank K (Q_g g)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => hBg_card_dim g
      rw [hsum_card, hQg_sum4] at hadd; omega
    -- Section `sec : Mat3 K →ₗ[K] (∀ g, B_g g)` via `(y ⊗ f) ↦ (fun g => (dirs g ⬝ᵥ y) • L_g g f)` has codim `1` in 10D `⊕ B_g`!
    -- Therefore EVERY `finrank (B_g g) ≤ 4`!
    let L_g (g : G_idx) : CR7Vec K →ₗ[K] B_g g := {
      toFun := fun f => ⟨∑ j : J_g g, (γ j.1.1 * trace (alg.W j.1.1 * vecMulVec x_star f)) • alg.V j.1.1,
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun f1 f2 => by
        apply Subtype.ext; simp only [vecMulVec_add_cr7, Matrix.mul_add, trace_add, mul_add, add_smul, Finset.sum_add_distrib, Submodule.coe_add]
      map_smul' := fun r f => by
        apply Subtype.ext; simp only [vecMulVec_smul_cr7, Matrix.mul_smul, trace_smul, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul, Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl; intro j _; congr 1; ring }
    let sec : CR7Mat K →ₗ[K] (∀ g : G_idx, B_g g) := {
      toFun := fun M g => ∑ r : Fin 3, dirs g r • L_g g (M r)
      map_add' := fun M1 M2 => by
        funext g; apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        change dirs g r • (L_g g (M1 r + M2 r)).1 = dirs g r • (L_g g (M1 r)).1 + dirs g r • (L_g g (M2 r)).1
        rw [map_add, Submodule.coe_add, smul_add]
      map_smul' := fun t M => by
        funext g; apply Subtype.ext
        simp only [RingHom.id_apply, Submodule.coe_sum, Submodule.coe_smul, Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change dirs g r • (L_g g (t • M r)).1 = t • (dirs g r • (L_g g (M r)).1)
        rw [map_smul, Submodule.coe_smul, smul_smul, smul_smul, mul_comm] }
    let σB : (∀ g : G_idx, B_g g) →ₗ[K] CR7Mat K := {
      toFun := fun x => ∑ g : G_idx, (x g : CR7Mat K)
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum] }
    have hσ_sec (M : CR7Mat K) : σB (sec M) = M := by
      have houter (y f : CR7Vec K) : σB (sec (vecMulVec y f)) = vecMulVec y f := by
        have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_star f) (vecMulVec y x₀)
        change vecMulVec y x₀ * vecMulVec x_star f =
          ∑ i : I, (trace (alg.W i * vecMulVec x_star f) * trace (alg.U i * vecMulVec y x₀)) • alg.V i at hrot
        have hlhs : vecMulVec y x₀ * vecMulVec x_star f = vecMulVec y f := by
          rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, dotProduct_comm, hx_star, one_smul]
        rw [hlhs] at hrot; conv_rhs => rw [hrot]
        have hsumJ : (∑ i : I, (trace (alg.W i * vecMulVec x_star f) * trace (alg.U i * vecMulVec y x₀)) • alg.V i) =
            ∑ j : J, (trace (alg.W j.1 * vecMulVec x_star f) * trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1 := by
          apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
          intro i hiJ
          have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr (not_not.mp hiJ)
          have htrU : trace (alg.U i * vecMulVec y x₀) = 0 := by
            rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hxU, zero_dotProduct]
          rw [htrU, mul_zero, zero_smul]
        rw [hsumJ, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := grp) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun g _ => ?_
        change (∑ r : Fin 3, dirs g r • (L_g g (y r • f)).1) = _
        have hl : (∑ r : Fin 3, dirs g r • (L_g g (y r • f)).1) = (dirs g ⬝ᵥ y) • (L_g g f).1 := by
          simp_rw [map_smul, Submodule.coe_smul, smul_smul, ← Finset.sum_smul]; rfl
        rw [hl]; change _ = ∑ j ∈ J_g g, (trace (alg.W j.1 * vecMulVec x_star f) * trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1
        rw [← Finset.sum_coe_sort (J_g g)]
        simp only [L_g, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htrU : trace (alg.U j.1.1 * vecMulVec y x₀) = γ j.1.1 * (dirs g ⬝ᵥ y) := by
          rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hU_outer j.1.1 j.1.2,
            show α j.1.1 = dirs g from congrArg Subtype.val (Finset.mem_filter.mp j.2).2,
            smul_dotProduct, smul_eq_mul, dotProduct_comm]
        rw [htrU, smul_smul]; congr 1; ring
      have hM : M = ∑ r : Fin 3, vecMulVec (Pi.single r 1) (M r) := by
        ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
      conv_lhs => rw [hM, map_sum, map_sum]
      conv_rhs => rw [hM]
      exact Finset.sum_congr rfl fun r _ => houter (Pi.single r 1) (M r)
    have hr_le4 (g : G_idx) : finrank K (B_g g) ≤ 4 := by
      have hsec_inj : Function.Injective sec := fun M1 M2 h => by
        have := congrArg σB h; rwa [hσ_sec, hσ_sec] at this
      have hsec9 : finrank K sec.range = 9 := by
        rw [LinearMap.finrank_range_of_inj hsec_inj, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one]
      let projG : (∀ h : G_idx, B_g h) →ₗ[K] B_g g := LinearMap.proj g
      have hcomp_le3 : finrank K (projG.comp sec).range ≤ 3 := by
        have hle : (projG.comp sec).range ≤ (L_g g).range := by
          rintro _ ⟨M, rfl⟩
          change ∑ r : Fin 3, dirs g r • L_g g (M r) ∈ (L_g g).range
          exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ⟨M r, rfl⟩
        have hL3 : finrank K (L_g g).range ≤ 3 := by
          have h := (L_g g).finrank_range_add_finrank_ker
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
        exact (Submodule.finrank_mono hle).trans hL3
      have hker_proj : finrank K projG.ker + finrank K (B_g g) = 10 := by
        have hsurj : Function.Surjective projG := fun b =>
          ⟨fun h => if hh : h = g then hh ▸ b else 0, by simp [projG]⟩
        have hrn := projG.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype, hBg_sum10] at hrn; omega
      have hinf_ker : finrank K ((sec.range ⊓ projG.ker : Submodule K ((h : G_idx) → B_g h))) +
          finrank K (projG.comp sec).range = 9 := by
        rw [LinearMap.range_comp]
        exact (cr7_subrank K ((h : G_idx) → B_g h) (B_g g) projG sec.range).trans hsec9
      have hinf_le_ker : finrank K ((sec.range ⊓ projG.ker : Submodule K ((h : G_idx) → B_g h))) ≤
          finrank K projG.ker := Submodule.finrank_mono inf_le_right
      omega
    -- Now every active `g` (`0 < d_g`) has `3 ≤ r_g g` and `d_g g ≤ 1` (since `d_g = 2` puts `14 - |g| ≥ 8` labels in a cross)!
    let qEquiv : Q_rep ≃ₗ[K] Q_sub :=
      LinearEquiv.ofBijective (qRep.codRestrict Q_sub fun C => ⟨C, rfl⟩)
        ⟨fun _ _ h => hqRep_inj (congrArg Subtype.val h), fun ⟨_, C, rfl⟩ => ⟨C, rfl⟩⟩
    let U_g (g : G_idx) : Submodule K (CR7Mat K) :=
      ((Q_g g).map qEquiv.symm.toLinearMap).map Q_rep.subtype
    have hUg_dim (g : G_idx) : finrank K (U_g g) = finrank K (Q_g g) := by
      rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
    have hUg_van (g : G_idx) (C : CR7Mat K) (hC : C ∈ U_g g) (j : J) (hj : grp j ≠ g) :
        trace (alg.W j.1 * C) = 0 := by
      obtain ⟨_, ⟨q, hqQ, rfl⟩, rfl⟩ := hC
      have h1 : qRep (qEquiv.symm q) j = q.1 j := congrFun (congrArg Subtype.val (qEquiv.apply_symm_apply q)) j
      rw [hqQ j hj] at h1; exact (mul_eq_zero.mp h1).resolve_left (hγ_nz j.1 j.2)
    have hUg_AC (g : G_idx) (C : CR7Mat K) (hC : C ∈ U_g g) (A : CR7Mat K) : A * C ∈ P ⊔ B_g g := by
      have hrot := alg.rotate.rotate.exact_formula C A
      change A * C = ∑ i : I, (trace (alg.W i * C) * trace (alg.U i * A)) • alg.V i at hrot
      rw [hrot]; refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hiG : i ∈ G
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiG, rfl⟩))
      · by_cases hgr : grp ⟨i, hiG⟩ = g
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩⟩, rfl⟩))
        · rw [hUg_van g C hC ⟨i, hiG⟩ hgr, zero_mul, zero_smul]; exact Submodule.zero_mem _
    have hact_r (g : G_idx) (hpos : 0 < finrank K (Q_g g)) : 3 ≤ finrank K (B_g g) := by
      have hne : U_g g ≠ ⊥ := fun hb => by rw [← hUg_dim g, hb, finrank_bot] at hpos; omega
      exact (hmodP_support_bound (B_g g) (hr_le4 g) (U_g g) (Submodule.map_subtype_le _ _) (hUg_AC g)).1 hne
    have hact_d (g : G_idx) : finrank K (Q_g g) ≤ 1 := by
      have hbd := hmodP_support_bound (B_g g) (hr_le4 g) (U_g g) (Submodule.map_subtype_le _ _) (hUg_AC g)
      have hle2 : finrank K (Q_g g) ≤ 2 := by rw [← hUg_dim g]; exact hbd.2.1
      by_contra hgt
      have hd2 : finrank K (U_g g) = 2 := by rw [hUg_dim g]; omega
      obtain ⟨f_g, hfg0, hfgz, hFfg⟩ := hbd.2.2 hd2
      have hli_sf : LinearIndependent K ![s, f_g] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have hdot : (a • s + b • f_g) ⬝ᵥ z_s = 0 := by rw [hab, zero_dotProduct]
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm s z_s, hsz, hfgz] at hdot
        have ha : a = 0 := by simpa using hdot
        rw [ha, zero_smul, zero_add] at hab; exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hfg0⟩
      have horth_sf : finrank K (coordinateOrthogonal (Submodule.span K ({s, f_g} : Set (CR7Vec K)))) = 1 := by
        have hsp2 : finrank K (Submodule.span K ({s, f_g} : Set (CR7Vec K))) = 2 := by
          have hr : Set.range (![s, f_g] : Fin 2 → CR7Vec K) = {s, f_g} := by ext v; simp [eq_comm, or_comm]
          rw [← hr, finrank_span_eq_card hli_sf, Fintype.card_fin]
        rw [finrank_coordinateOrthogonal, Fintype.card_fin, hsp2]
      have horth_sf_ne2 : coordinateOrthogonal (Submodule.span K ({s, f_g} : Set (CR7Vec K))) ≠ ⊥ :=
        fun h => by rw [h, finrank_bot] at horth_sf; omega
      obtain ⟨z_g, hzg_mem, hzg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_sf_ne2
      have hzs_g : s ⬝ᵥ z_g = 0 := hzg_mem s (Submodule.subset_span (by simp))
      have hzf_g : f_g ⬝ᵥ z_g = 0 := hzg_mem f_g (Submodule.subset_span (by simp))
      let S_out : Set I := {i : I | ∃ hi : i ∈ J, grp ⟨i, hi⟩ ≠ g}
      have hSout_sub : S_out ⊆ {i : I | alg.W i ∈ crossSubspace x₀ z_g} := by
        rintro i ⟨hiJ, hne'⟩
        have hsf_orth : coordinateOrthogonal (Submodule.span K ({s, f_g} : Set (CR7Vec K))) = Submodule.span K {z_g} :=
          eq_span_singleton_of_mem_of_finrank_eq_one horth_sf hzg_mem hzg0
        have hWF (v : CR7Vec K) (hv : v ∈ F) : alg.W i *ᵥ v ∈ Submodule.span K {z_g} := by
          rw [← hsf_orth]; intro w hw
          rw [Submodule.span_insert] at hw
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
          obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hw1
          obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hw2
          have h1 : s ⬝ᵥ (alg.W i *ᵥ v) = 0 := by
            simpa [Coefficients.gamma, traceCoordinates, trace_mul_vecMulVec_cr7] using
              (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hv) i hiJ
          have h2 : f_g ⬝ᵥ (alg.W i *ᵥ v) = 0 := by
            simpa [trace_mul_vecMulVec_cr7] using hUg_van g (vecMulVec v f_g) (hFfg v hv) ⟨i, hiJ⟩ hne'
          change (c1 • s + c2 • f_g) ⬝ᵥ (alg.W i *ᵥ v) = 0
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h1, h2, smul_zero, smul_zero, add_zero]
        obtain ⟨z_d, hzd⟩ := exists_dotProduct_eq_one z_g hzg0
        refine ⟨fun c => z_d ⬝ᵥ (alg.W i *ᵥ (Pi.single c 1 - x₀ c • x_star)), alg.W i *ᵥ x_star, ?_⟩
        ext r c
        have hpm : Pi.single c (1 : K) - x₀ c • x_star ∈ F := by
          rw [hF_eq]; change x₀ ⬝ᵥ (Pi.single c (1 : K) - x₀ c • x_star) = 0
          rw [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, dotProduct_comm x₀ x_star,
            hx_star, smul_eq_mul, mul_one, sub_self]
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hWF _ hpm)
        have huc : z_d ⬝ᵥ (alg.W i *ᵥ (Pi.single c 1 - x₀ c • x_star)) = t := by
          rw [← ht, dotProduct_smul, hzd, smul_eq_mul, mul_one]
        have hcol : Pi.single c (1 : K) = (Pi.single c (1 : K) - x₀ c • x_star) + x₀ c • x_star := by abel
        have hWc : (alg.W i *ᵥ Pi.single c 1) r = alg.W i r c := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [← hWc]; conv_lhs => rw [hcol, Matrix.mulVec_add, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, vecMulVec_apply]
        rw [huc, ← ht]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hSout_card : S_out.ncard = 14 - (J_g g).card := by
        have hadd := card_filter_add_card_filter_not_cr7 (fun j : J => grp j = g)
        rw [hJ14] at hadd
        have heq : S_out = Subtype.val '' ((Finset.univ.filter (fun j : J => ¬ grp j = g) : Finset J) : Set J) := by
          ext i; simp [S_out]
        rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]; dsimp only [J_g]; omega
      have hJg_le6 : (J_g g).card ≤ 6 := by have := hBg_card_dim g; have := hr_le4 g; omega
      have h7 := (Set.ncard_le_ncard hSout_sub (Set.toFinite _)).trans
        (alg.cross_subspace_capacity_le_seven hl x₀ z_g hx₀_ne hzg0)
      omega
    exact seven_plane_common_input_invariant_impossible (fun g => finrank K (B_g g))
      (fun g => finrank K (Q_g g)) hBg_sum10 hQg_sum4 hact_r hact_d
  -- §4: Non-invariant `Q_sub` via `W56.seven_plane_noninvariant_bilinear_commutation` → unique `G_ex` + ordinary singletons `O`!
  let Q_in_B : Submodule K (sevenPlaneMapB alg J).ker := Q_sub.comap (sevenPlaneMapB alg J).ker.subtype
  have hQinB4 : finrank K Q_in_B = 4 := by
    rw [← Submodule.finrank_map_subtype_eq, map_comap_subtype_eq_cr7 hQ_le_kerB, hQ4]
  obtain ⟨k₀, hk0_not⟩ : ∃ k₀ : (sevenPlaneMapB alg J).ker, k₀ ∉ Q_in_B := by
    by_contra! hall
    have htop : Q_in_B = ⊤ := eq_top_iff.mpr fun k _ => hall k
    rw [htop, finrank_top, hkerB5] at hQinB4; omega
  have hQ_sup_k0 : Q_in_B ⊔ Submodule.span K {k₀} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdisj : Q_in_B ⊓ Submodule.span K {k₀} = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x ⟨hxQ, hxk⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxk
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso; apply hk0_not
        have := Q_in_B.smul_mem c⁻¹ hxQ; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have hk0_ne : k₀ ≠ 0 := fun h => hk0_not (h ▸ Submodule.zero_mem _)
    have hs' := Submodule.finrank_sup_add_finrank_inf_eq Q_in_B (Submodule.span K {k₀})
    rw [hdisj, finrank_bot, add_zero, hQinB4, finrank_span_singleton hk0_ne] at hs'; omega
  have hQ_disj_k0 : Q_in_B ⊓ Submodule.span K {k₀} = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxQ, hxk⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxk
    by_cases hc : c = 0
    · rw [hc, zero_smul]
    · exfalso; apply hk0_not
      have := Q_in_B.smul_mem c⁻¹ hxQ; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hisCompl_k0 : IsCompl (Submodule.span K {k₀}) Q_in_B :=
    ⟨by rw [disjoint_iff, inf_comm]; exact hQ_disj_k0, by rw [codisjoint_iff, sup_comm]; exact hQ_sup_k0⟩
  have hk0_ne : k₀ ≠ 0 := fun h => hk0_not (h ▸ Submodule.zero_mem _)
  let proj_k0 := (Submodule.span K {k₀}).projectionOnto Q_in_B hisCompl_k0
  obtain ⟨coord_k0,hcoord_k0,hcoord_inj⟩ := cr7_coord K (sevenPlaneMapB alg J).ker k₀ hk0_ne
  let ℓ : (sevenPlaneMapB alg J).ker →ₗ[K] K := coord_k0.comp proj_k0
  have hℓ_k0 : ℓ k₀ = 1 := by
    have hp : proj_k0 k₀ = ⟨k₀, Submodule.subset_span rfl⟩ :=
      Submodule.projectionOnto_apply_left hisCompl_k0 ⟨k₀, Submodule.subset_span rfl⟩
    change coord_k0 (proj_k0 k₀) = 1; rw [hp]
    exact hcoord_k0
  have hℓ_ker : ℓ.ker = Q_in_B := by
    ext k; constructor
    · intro hk
      have h0 : coord_k0 (proj_k0 k) = 0 := hk
      have hpk0 : proj_k0 k = 0 := hcoord_inj _ h0
      have hmem_sup : k ∈ Submodule.span K {k₀} ⊔ Q_in_B := by rw [hisCompl_k0.codisjoint.eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hmem_sup
      have ha0 : a = 0 := by
        have hp_a : proj_k0 a = ⟨a, ha⟩ := (Submodule.span K {k₀}).projectionOnto_apply_left hisCompl_k0 ⟨a, ha⟩
        have hp_b : proj_k0 b = 0 := (Submodule.span K {k₀}).projectionOnto_apply_right hisCompl_k0 ⟨b, hb⟩
        have h1 : proj_k0 (a + b) = ⟨a, ha⟩ := by rw [map_add, hp_a, hp_b, add_zero]
        rw [hpk0] at h1; exact (congrArg Subtype.val h1).symm
      simpa [ha0] using hb
    · intro hk
      have hp_k : proj_k0 k = 0 := (Submodule.span K {k₀}).projectionOnto_apply_right hisCompl_k0 ⟨k, hk⟩
      change coord_k0 (proj_k0 k) = 0; rw [hp_k, map_zero]
  let D_lin : CR7Vec K →ₗ[K] ((J → K) →ₗ[K] (J → K)) := {
    toFun := fun y => sevenPlaneDiagOp (fun j : J => α j.1) y
    map_add' := fun y1 y2 => by ext c j; simp [sevenPlaneDiagOp, dotProduct_add, add_mul]
    map_smul' := fun r y => by ext c j; simp [sevenPlaneDiagOp, dotProduct_smul, mul_assoc] }
  have hDQ_mem : ∀ y : CR7Vec K, ∀ q : ℓ.ker, D_lin y q.1.1 ∈ (sevenPlaneMapB alg J).ker := by
    intro y q
    have hqE : q.1.1 ∈ (sevenPlaneExtMapE alg α J).ker := by
      have hqB : q.1 ∈ Q_in_B := by rw [← hℓ_ker]; exact q.2
      change q.1.1 ∈ qRep.range at hqB
      rwa [hkerE_eq_qRep]
    exact (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J q.1.1).mp hqE y
  let u_lin : CR7Vec K →ₗ[K] CR7Mat K := {
    toFun := fun y => sevenPlaneMapB alg J (D_lin y k₀.1)
    map_add' := fun y1 y2 => by rw [map_add, LinearMap.add_apply, map_add]
    map_smul' := fun r y => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hBu : ∀ (y : CR7Vec K) (k : (sevenPlaneMapB alg J).ker),
      sevenPlaneMapB alg J (D_lin y k.1) = ℓ k • u_lin y := by
    intro y k
    have hdiff : k - ℓ k • k₀ ∈ ℓ.ker := by rw [LinearMap.mem_ker, map_sub, map_smul, hℓ_k0, smul_eq_mul, mul_one, sub_self]
    have h0 := hDQ_mem y ⟨k - ℓ k • k₀, hdiff⟩
    rw [LinearMap.mem_ker] at h0
    have h1 : D_lin y (k - ℓ k • k₀).1 = D_lin y k.1 - ℓ k • D_lin y k₀.1 := by
      change D_lin y (k.1 - ℓ k • k₀.1) = _; rw [map_sub, map_smul]
    rw [h1, map_sub, map_smul] at h0
    exact sub_eq_zero.mp h0
  have hfail : ∃ (z₀ : CR7Vec K) (q₀ : ℓ.ker), ℓ ⟨D_lin z₀ q₀.1.1, hDQ_mem z₀ q₀⟩ ≠ 0 := by
    by_contra! hall
    apply hnot_inv_Q; intro y q hq
    have hq_ker : (⟨q, hQ_le_kerB hq⟩ : (sevenPlaneMapB alg J).ker) ∈ ℓ.ker := hℓ_ker.symm ▸ hq
    have h0 := hall y ⟨⟨q, hQ_le_kerB hq⟩, hq_ker⟩
    have hm : (⟨D_lin y q, hDQ_mem y ⟨⟨q, hQ_le_kerB hq⟩, hq_ker⟩⟩ : (sevenPlaneMapB alg J).ker) ∈ ℓ.ker := h0
    have hm' : (⟨D_lin y q, hDQ_mem y ⟨⟨q, hQ_le_kerB hq⟩, hq_ker⟩⟩ : (sevenPlaneMapB alg J).ker) ∈ Q_in_B := by
      rw [← hℓ_ker]; exact hm
    exact hm'
  obtain ⟨γ_lin, u₀, hγlin_ne, hu_eq, hγker_kill⟩ :=
    seven_plane_noninvariant_bilinear_commutation (sevenPlaneMapB alg J) ℓ
      (fun c => ⟨c • k₀, by rw [map_smul, hℓ_k0, smul_eq_mul, mul_one]⟩)
      D_lin (fun y z x => by ext j; simp [D_lin, sevenPlaneDiagOp]; ring)
      hDQ_mem u_lin hBu hfail
  -- Check `u₀ ≠ 0` and `y₀ ∈ γ_lin.ker` (so `Y' := γ_lin.ker` has dim 2 and contains `y₀`)!
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    have hk0_E : k₀.1 ∈ (sevenPlaneExtMapE alg α J).ker := by
      rw [seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker]; intro y
      rw [LinearMap.mem_ker]; change sevenPlaneMapB alg J (D_lin y k₀.1) = 0
      rw [hBu y k₀, hu_eq y, h0, smul_zero, smul_zero]
    rw [hkerE_eq_qRep] at hk0_E; exact hk0_not hk0_E
  have hy0_in_Y' : y₀ ∈ γ_lin.ker := by
    rw [LinearMap.mem_ker]
    have h1 : u_lin y₀ = 0 := by
      change sevenPlaneMapB alg J (sevenPlaneDiagOp (fun j : J => α j.1) y₀ k₀.1) = 0
      have hid : sevenPlaneDiagOp (fun j : J => α j.1) y₀ k₀.1 = k₀.1 := by
        ext j; simp [sevenPlaneDiagOp, hα_y₀ j.1 j.2]
      rw [hid]; exact k₀.2
    rw [hu_eq y₀] at h1; exact (smul_eq_zero.mp h1).resolve_right hu0_ne
  have hY'_dim : finrank K γ_lin.ker = 2 := by
    have hr1 : finrank K γ_lin.range = 1 := by
      have hle1 : finrank K γ_lin.range ≤ 1 := by have := Submodule.finrank_le γ_lin.range; rwa [finrank_self] at this
      have hne0 : γ_lin.range ≠ ⊥ := fun hb => hγlin_ne (LinearMap.range_eq_bot.mp hb)
      have hpos : finrank K γ_lin.range ≠ 0 := fun h0 => hne0 (Submodule.finrank_eq_zero.mp h0)
      omega
    have hrn := γ_lin.finrank_range_add_finrank_ker
    rw [hr1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn; omega
  have hy0_ne : y₀ ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, True := by
      by_contra! hall; have h0 : Fintype.card J = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun j => (hall j).elim⟩; omega
    intro hz; have h1 := hα_y₀ j₀.1 j₀.2; rw [hz, dotProduct_zero] at h1; exact one_ne_zero h1.symm
  obtain ⟨y₁, hy1_Y', hy1_not⟩ : ∃ y₁ ∈ γ_lin.ker, y₁ ∉ Submodule.span K ({y₀} : Set (CR7Vec K)) := by
    by_contra! hall
    have hle : γ_lin.ker ≤ Submodule.span K ({y₀} : Set (CR7Vec K)) := fun v hv => hall v hv
    have hm := Submodule.finrank_mono hle
    rw [hY'_dim, finrank_span_singleton hy0_ne] at hm; omega
  -- Split `ker B_J` AND `Q_sub` along `λ j := α j.1 ⬝ᵥ y₁`!
  let lam_Y : J → K := fun j => α j.1 ⬝ᵥ y₁
  let α_Y : J → CR7Vec K := fun j => ![1, lam_Y j, 0]
  have hD_Y_eq (w : CR7Vec K) (c : J → K) :
      sevenPlaneDiagOp α_Y w c = D_lin (w 0 • y₀ + w 1 • y₁) c := by
    ext j; simp only [sevenPlaneDiagOp, D_lin, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    have hL : α_Y j ⬝ᵥ w = w 0 + lam_Y j * w 1 := by
      simp [α_Y, dotProduct, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val', Matrix.head_fin_const]; try ring
    have hR : α j.1 ⬝ᵥ (w 0 • y₀ + w 1 • y₁) = w 0 + lam_Y j * w 1 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hα_y₀ j.1 j.2]
      simp only [smul_eq_mul, mul_one, lam_Y]; ring
    rw [hL, hR]
  have hinv_kerB_Y : ∀ w : CR7Vec K, ∀ q ∈ (sevenPlaneMapB alg J).ker,
      sevenPlaneDiagOp α_Y w q ∈ (sevenPlaneMapB alg J).ker := fun w q hq => by
    rw [hD_Y_eq]; exact hγker_kill _ (γ_lin.ker.add_mem (γ_lin.ker.smul_mem _ hy0_in_Y') (γ_lin.ker.smul_mem _ hy1_Y')) ⟨q, hq⟩
  have hinv_Q_Y : ∀ w : CR7Vec K, ∀ q ∈ Q_sub,
      sevenPlaneDiagOp α_Y w q ∈ Q_sub := fun w q hq => by
    rw [hD_Y_eq]; change D_lin (w 0 • y₀ + w 1 • y₁) q ∈ qRep.range
    rw [← hkerE_eq_qRep, seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker]; intro z
    have hcomm : D_lin z (D_lin (w 0 • y₀ + w 1 • y₁) q) = D_lin (w 0 • y₀ + w 1 • y₁) (D_lin z q) := by
      ext j; simp [D_lin, sevenPlaneDiagOp]; ring
    change D_lin z (D_lin (w 0 • y₀ + w 1 • y₁) q) ∈ (sevenPlaneMapB alg J).ker
    rw [hcomm]
    have hDz : D_lin z q ∈ (sevenPlaneMapB alg J).ker :=
      (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J q).mp (hkerE_eq_qRep.symm ▸ hq) z
    exact hγker_kill _ (γ_lin.ker.add_mem (γ_lin.ker.smul_mem _ hy0_in_Y') (γ_lin.ker.smul_mem _ hy1_Y')) ⟨D_lin z q, hDz⟩
  let BlkVals : Finset K := Finset.univ.image lam_Y
  let K_blk : BlkVals → Submodule K (sevenPlaneMapB alg J).ker := fun b => {
    carrier := {q | ∀ j : J, lam_Y j ≠ b.1 → q.1 j = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun h1 h2 j hj => by simp [h1 j hj, h2 j hj]
    smul_mem' := fun c _ h j hj => by simp [h j hj] }
  let Q_blk : BlkVals → Submodule K Q_sub := fun b => {
    carrier := {q | ∀ j : J, lam_Y j ≠ b.1 → q.1 j = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun h1 h2 j hj => by simp [h1 j hj, h2 j hj]
    smul_mem' := fun c _ h j hj => by simp [h j hj] }
  have hKblk_sum5 : (∑ b : BlkVals, finrank K (K_blk b)) = 5 := by
    obtain ⟨G', _, dirs', K', proj', _, hK'supp, hproj'sum, _, _⟩ :=
      seven_plane_diag_invariance_spectral_split α_Y (sevenPlaneMapB alg J).ker hinv_kerB_Y
    have hsup : (⨆ b : BlkVals, K_blk b) = ⊤ := by
      rw [eq_top_iff]; intro q _; rw [← hproj'sum q]; refine Submodule.sum_mem _ fun g' _ => ?_
      by_cases h0 : (proj' g' q : (sevenPlaneMapB alg J).ker) = 0
      · rw [h0]; exact Submodule.zero_mem _
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, ((proj' g' q : (sevenPlaneMapB alg J).ker).1 j₀) ≠ 0 := by
          by_contra! hall; apply h0; apply Subtype.ext; ext j; exact hall j
        have hdg' : α_Y j₀ = dirs' g' := by by_contra hne'; exact hj₀ (hK'supp g' (proj' g' q) j₀ hne')
        refine Submodule.mem_iSup_of_mem ⟨lam_Y j₀, Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩⟩ (fun j hj => ?_)
        exact hK'supp g' (proj' g' q) j (fun heq => hj (by have := congrFun (heq.trans hdg'.symm) 1; simpa [α_Y] using this))
    let σ : (∀ b : BlkVals, K_blk b) →ₗ[K] (sevenPlaneMapB alg J).ker := {
      toFun := fun x => ∑ b : BlkVals, (x b : (sevenPlaneMapB alg J).ker)
      map_add' := fun x y => by
        have h : ∀ b : BlkVals, ((x + y) b : (sevenPlaneMapB alg J).ker) = (x b : (sevenPlaneMapB alg J).ker) + (y b : (sevenPlaneMapB alg J).ker) := fun _ => rfl
        simp only [h, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        have h : ∀ b : BlkVals, ((r • x) b : (sevenPlaneMapB alg J).ker) = r • (x b : (sevenPlaneMapB alg J).ker) := fun _ => rfl
        simp only [h, Finset.smul_sum, RingHom.id_apply] }
    have hbij : Function.Bijective σ :=
      ⟨by refine cr7_injective K (∀ j : BlkVals, K_blk j) (sevenPlaneMapB alg J).ker σ ?_; intro x hx; funext b; apply Subtype.ext; apply Subtype.ext; funext j
          by_cases hj : lam_Y j = b.1
          · have h0 : (∑ b : BlkVals, (x b).1.1 j) = 0 := by
              have h1 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
              dsimp only [σ] at h1
              simpa [Submodule.coe_sum, Finset.sum_apply] using h1
            rw [Finset.sum_eq_single b (fun c _ hne' => (x c).2 j (by rw [hj]; exact fun heq => hne' (Subtype.ext heq.symm))) (fun hm => False.elim (hm (Finset.mem_univ b)))] at h0
            exact h0
          · exact (x b).2 j hj,
       by rw [← LinearMap.range_eq_top, ← hsup]; apply le_antisymm
          · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem b (x b).2
          · apply iSup_le; intro b v hv
            refine ⟨fun c => if hc : c = b then hc ▸ ⟨v, hv⟩ else 0, ?_⟩
            change ∑ c : BlkVals, _ = v
            rw [Finset.sum_eq_single b (fun c _ hne' => by simp [hne']) (by simp)]; simp⟩
    have heq := (LinearEquiv.ofBijective σ hbij).finrank_eq
    exact (cr7_dimension K BlkVals (fun g => K_blk g)).symm.trans (heq.trans hkerB5)
  have hQblk_sum4 : (∑ b : BlkVals, finrank K (Q_blk b)) = 4 := by
    obtain ⟨G', _, dirs', Q', proj', _, hQ'supp, hproj'sum, _, _⟩ :=
      seven_plane_diag_invariance_spectral_split α_Y Q_sub hinv_Q_Y
    have hsup : (⨆ b : BlkVals, Q_blk b) = ⊤ := by
      rw [eq_top_iff]; intro q _; rw [← hproj'sum q]; refine Submodule.sum_mem _ fun g' _ => ?_
      by_cases h0 : (proj' g' q : Q_sub) = 0
      · rw [h0]; exact Submodule.zero_mem _
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, ((proj' g' q : Q_sub).1 j₀) ≠ 0 := by
          by_contra! hall; apply h0; apply Subtype.ext; ext j; exact hall j
        have hdg' : α_Y j₀ = dirs' g' := by by_contra hne'; exact hj₀ (hQ'supp g' (proj' g' q) j₀ hne')
        refine Submodule.mem_iSup_of_mem ⟨lam_Y j₀, Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩⟩ (fun j hj => ?_)
        exact hQ'supp g' (proj' g' q) j (fun heq => hj (by have := congrFun (heq.trans hdg'.symm) 1; simpa [α_Y] using this))
    let σ : (∀ b : BlkVals, Q_blk b) →ₗ[K] Q_sub := {
      toFun := fun x => ∑ b : BlkVals, (x b : Q_sub)
      map_add' := fun x y => by
        have h : ∀ b : BlkVals, ((x + y) b : Q_sub) = (x b : Q_sub) + (y b : Q_sub) := fun _ => rfl
        simp only [h, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        have h : ∀ b : BlkVals, ((r • x) b : Q_sub) = r • (x b : Q_sub) := fun _ => rfl
        simp only [h, Finset.smul_sum, RingHom.id_apply] }
    have hbij : Function.Bijective σ :=
      ⟨by refine cr7_injective K (∀ j : BlkVals, Q_blk j) Q_sub σ ?_; intro x hx; funext b; apply Subtype.ext; apply Subtype.ext; funext j
          by_cases hj : lam_Y j = b.1
          · have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
            simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply] at h0
            rw [Finset.sum_eq_single b (fun c _ hne' => (x c).2 j (by rw [hj]; exact fun heq => hne' (Subtype.ext heq.symm))) (fun hm => False.elim (hm (Finset.mem_univ b)))] at h0
            exact h0
          · exact (x b).2 j hj,
       by rw [← LinearMap.range_eq_top, ← hsup]; apply le_antisymm
          · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem b (x b).2
          · apply iSup_le; intro b v hv
            refine ⟨fun c => if hc : c = b then hc ▸ ⟨v, hv⟩ else 0, ?_⟩
            change ∑ c : BlkVals, _ = v
            rw [Finset.sum_eq_single b (fun c _ hne' => by simp [hne']) (by simp)]; simp⟩
    have heq := (LinearEquiv.ofBijective σ hbij).finrank_eq
    exact (cr7_dimension K BlkVals (fun g => Q_blk g)).symm.trans (heq.trans hQ4)
  have hQblk_le_Kblk (b : BlkVals) : finrank K (Q_blk b) ≤ finrank K (K_blk b) := by
    let emb : Q_blk b →ₗ[K] K_blk b := {
      toFun := fun q => ⟨⟨q.1.1, hQ_le_kerB q.1.2⟩, q.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : K_blk b => x.1.1) h))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  -- Unique exceptional block `b_ex : BlkVals` (`finrank (Q_blk b_ex) + 1 = finrank (K_blk b_ex)`),
  -- and for all `b ≠ b_ex`, `finrank (Q_blk b) = finrank (K_blk b)` (so every `q ∈ K_blk b` lies in `Q_sub = ker E`!).
  obtain ⟨b_ex, hb_ex_lt⟩ : ∃ b_ex : BlkVals, finrank K (Q_blk b_ex) < finrank K (K_blk b_ex) := by
    by_contra! hall
    have hge : ∑ b : BlkVals, finrank K (K_blk b) ≤ ∑ b : BlkVals, finrank K (Q_blk b) :=
      Finset.sum_le_sum fun b _ => hall b
    omega
  have hord_eq (b : BlkVals) (hb : b ≠ b_ex) : finrank K (Q_blk b) = finrank K (K_blk b) := by
    by_contra hne'
    have hlt : finrank K (Q_blk b) < finrank K (K_blk b) := lt_of_le_of_ne (hQblk_le_Kblk b) hne'
    have hdiff : ∑ c : BlkVals, (finrank K (K_blk c) - finrank K (Q_blk c)) = 1 := by
      have h1 : (∑ c : BlkVals, (finrank K (K_blk c) - finrank K (Q_blk c))) + ∑ c : BlkVals, finrank K (Q_blk c) =
          ∑ c : BlkVals, finrank K (K_blk c) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hQblk_le_Kblk c)
      omega
    have hpair : (finrank K (K_blk b_ex) - finrank K (Q_blk b_ex)) +
        (finrank K (K_blk b) - finrank K (Q_blk b)) ≤
        ∑ c : BlkVals, (finrank K (K_blk c) - finrank K (Q_blk c)) := by
      have hsp : ∑ c ∈ ({b_ex, b} : Finset BlkVals), (finrank K (K_blk c) - finrank K (Q_blk c)) =
          (finrank K (K_blk b_ex) - finrank K (Q_blk b_ex)) + (finrank K (K_blk b) - finrank K (Q_blk b)) :=
        Finset.sum_pair hb.symm
      rw [← hsp]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hord_K_in_Q (b : BlkVals) (hb : b ≠ b_ex) (q : K_blk b) : q.1.1 ∈ Q_sub := by
    let emb : Q_blk b →ₗ[K] K_blk b := {
      toFun := fun x => ⟨⟨x.1.1, hQ_le_kerB x.1.2⟩, x.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : K_blk b => x.1.1) h))
    have hsurj : Function.Surjective emb :=
      cr7_bij K (Q_blk b) (K_blk b) emb (hord_eq b hb) hinj
    obtain ⟨x, hx⟩ := hsurj q
    have h1 : x.1.1 = q.1.1 := congrArg (fun y : K_blk b => y.1.1) hx
    rw [← h1]; exact x.1.2
  -- Define `G_ex := {j : J | lam_Y j = b_ex.1}` and `O_set := {j : J | lam_Y j ≠ b_ex.1}`!
  -- Split `O_set` further by full `α j.1` into ordinary groups `OrdIdx`!
  let G_ex : Finset J := Finset.univ.filter (fun j : J => lam_Y j = b_ex.1)
  let O_fin : Finset J := Finset.univ.filter (fun j : J => lam_Y j ≠ b_ex.1)
  let OrdDirs : Finset (CR7Vec K) := O_fin.image (fun j : J => α j.1)
  -- Unified group index `GrpIdx := Option OrdDirs` (`none` = exceptional block `G_ex`, `some h` = ordinary group `h`)!
  let grp2 : J → Option OrdDirs := fun j =>
    if hj : lam_Y j = b_ex.1 then none
    else some ⟨α j.1, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩⟩
  let J2 : Option OrdDirs → Finset J := fun g => Finset.univ.filter (fun j : J => grp2 j = g)
  let B2 : Option OrdDirs → Submodule K (CR7Mat K) := fun g =>
    Submodule.span K (Set.range fun j : J2 g => alg.V j.1.1)
  let K2 : Option OrdDirs → Submodule K (sevenPlaneMapB alg J).ker := fun g => {
    carrier := {q | ∀ j : J, grp2 j ≠ g → q.1 j = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun h1 h2 j hj => by simp [h1 j hj, h2 j hj]
    smul_mem' := fun c _ h j hj => by simp [h j hj] }
  -- Prove `⨆ g : Option OrdDirs, K2 g = ⊤` (each ordinary `K_blk b` splits by full `α j.1` since `K_blk b ≤ Q_sub = ker E`!):
  have hK2_sup : (⨆ g : Option OrdDirs, K2 g) = ⊤ := by
    -- First show `⨆ b : BlkVals, K_blk b = ⊤`, then split each `b ≠ b_ex` by full `α`!
    have hKblk_sup : (⨆ b : BlkVals, K_blk b) = ⊤ := by
      let σ : (∀ b : BlkVals, K_blk b) →ₗ[K] (sevenPlaneMapB alg J).ker := {
        toFun := fun x => ∑ b : BlkVals, (x b : (sevenPlaneMapB alg J).ker)
        map_add' := fun x y => by
          have h : ∀ b : BlkVals, ((x + y) b : (sevenPlaneMapB alg J).ker) = (x b : (sevenPlaneMapB alg J).ker) + (y b : (sevenPlaneMapB alg J).ker) := fun _ => rfl
          simp only [h, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          have h : ∀ b : BlkVals, ((r • x) b : (sevenPlaneMapB alg J).ker) = r • (x b : (sevenPlaneMapB alg J).ker) := fun _ => rfl
          simp only [h, Finset.smul_sum, RingHom.id_apply] }
      have hinj : Function.Injective σ := by
        refine cr7_injective K (∀ j : BlkVals, K_blk j) (sevenPlaneMapB alg J).ker σ ?_; intro x hx; funext b; apply Subtype.ext; apply Subtype.ext; funext j
        by_cases hj : lam_Y j = b.1
        · have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
          simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply] at h0
          rw [Finset.sum_eq_single b (fun c _ hne' => (x c).2 j (by rw [hj]; exact fun heq => hne' (Subtype.ext heq.symm))) (fun hm => False.elim (hm (Finset.mem_univ b)))] at h0
          exact h0
        · exact (x b).2 j hj
      have hsurj : Function.Surjective σ :=
        cr7_bij K (∀ b : BlkVals, K_blk b) (sevenPlaneMapB alg J).ker σ (((cr7_dimension K BlkVals (fun b => K_blk b)).trans hKblk_sum5).trans hkerB5.symm) hinj
      rw [eq_top_iff]; intro q _; obtain ⟨x, rfl⟩ := hsurj q
      exact Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem b (x b).2
    rw [eq_top_iff, ← hKblk_sup]; apply iSup_le; intro b
    by_cases hb : b = b_ex
    · refine le_trans ?_ (le_iSup K2 none)
      intro q hq j hj
      have hb' : b.1 = b_ex.1 := congrArg Subtype.val hb
      have hne' : lam_Y j ≠ b.1 := fun heq => hj (by simp [grp2, heq, hb'])
      exact hq j hne'
    · -- `K_blk b` mapped into `J → K` is invariant under ALL `sevenPlaneDiagOp α z`!
      let Kb_full : Submodule K (J → K) := (K_blk b).map (sevenPlaneMapB alg J).ker.subtype
      have hKb_inv : ∀ z : CR7Vec K, ∀ q ∈ Kb_full, sevenPlaneDiagOp (fun j : J => α j.1) z q ∈ Kb_full := by
        rintro z _ ⟨q, hqK, rfl⟩
        have hqE : q.1 ∈ (sevenPlaneExtMapE alg α J).ker := hkerE_eq_qRep ▸ hord_K_in_Q b hb ⟨q, hqK⟩
        have hDzB : sevenPlaneDiagOp (fun j : J => α j.1) z q.1 ∈ (sevenPlaneMapB alg J).ker :=
          (seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker alg α J q.1).mp hqE z
        refine ⟨⟨sevenPlaneDiagOp (fun j : J => α j.1) z q.1, hDzB⟩, ?_, rfl⟩
        intro j hj; simp only [sevenPlaneDiagOp, LinearMap.coe_mk, AddHom.coe_mk, hqK j hj, mul_zero]
      obtain ⟨G', _, dirs', Kg', proj', _, hKg'supp, hproj'sum, _, _⟩ :=
        seven_plane_diag_invariance_spectral_split (fun j : J => α j.1) Kb_full hKb_inv
      intro q hqK
      have hqm : q.1 ∈ Kb_full := ⟨q, hqK, rfl⟩
      have hsum := congrArg Subtype.val (hproj'sum ⟨q.1, hqm⟩)
      simp only [Submodule.coe_sum] at hsum
      have hpg_mem (g' : G') : (proj' g' ⟨q.1, hqm⟩).1.1 ∈ (sevenPlaneMapB alg J).ker := by
        obtain ⟨q', _, hq'⟩ := (proj' g' ⟨q.1, hqm⟩).1.2; rw [← hq']; exact q'.2
      have hq_eq : q = ∑ g' : G', (⟨(proj' g' ⟨q.1, hqm⟩).1.1, hpg_mem g'⟩ : (sevenPlaneMapB alg J).ker) := by
        apply Subtype.ext; simpa [Submodule.coe_sum] using hsum.symm
      rw [hq_eq]; refine Submodule.sum_mem _ fun g' _ => ?_
      by_cases h0 : (proj' g' ⟨q.1, hqm⟩).1.1 = 0
      · have : (⟨(proj' g' ⟨q.1, hqm⟩).1.1, hpg_mem g'⟩ : (sevenPlaneMapB alg J).ker) = 0 := Subtype.ext h0
        rw [this]; exact Submodule.zero_mem _
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : J, (proj' g' ⟨q.1, hqm⟩).1.1 j₀ ≠ 0 := by
          by_contra! hall; apply h0; ext j; exact hall j
        have hdg' : α j₀.1 = dirs' g' := by by_contra hne'; exact hj₀ (hKg'supp g' (proj' g' ⟨q.1, hqm⟩) j₀ hne')
        have hlam0 : lam_Y j₀ = b.1 := by
          obtain ⟨q', hq'K, hq'eq⟩ := (proj' g' ⟨q.1, hqm⟩).1.2
          by_contra hne'; exact hj₀ (by rw [← hq'eq]; exact hq'K j₀ hne')
        have hlam_ne : lam_Y j₀ ≠ b_ex.1 := by rw [hlam0]; exact fun heq => hb (Subtype.ext heq)
        let oh : OrdDirs := ⟨α j₀.1, Finset.mem_image.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hlam_ne⟩, rfl⟩⟩
        refine Submodule.mem_iSup_of_mem (some oh) (fun j hj => ?_)
        by_cases hjb : lam_Y j = b.1
        · have hα_ne : α j.1 ≠ dirs' g' := fun heq => by
            apply hj; have hjne : lam_Y j ≠ b_ex.1 := by rw [hjb]; exact fun h => hb (Subtype.ext h)
            simp [grp2, hjne, oh, heq.trans hdg'.symm]
          exact hKg'supp g' (proj' g' ⟨q.1, hqm⟩) j hα_ne
        · obtain ⟨q', hq'K, hq'eq⟩ := (proj' g' ⟨q.1, hqm⟩).1.2
          rw [← hq'eq]; exact hq'K j hjb
  -- Hence `∑ g : Option OrdDirs, finrank (K2 g) = 5`, `(J2 g).card = finrank (B2 g) + finrank (K2 g)`,
  -- `∑ g, finrank (B2 g) = 9`, `⨆ g, B2 g = ⊤`, and direct-sum projections `P2`!
  have hK2_sum5 : (∑ g : Option OrdDirs, finrank K (K2 g)) = 5 := by
    let σ : (∀ g : Option OrdDirs, K2 g) →ₗ[K] (sevenPlaneMapB alg J).ker := {
      toFun := fun x => ∑ g : Option OrdDirs, (x g : (sevenPlaneMapB alg J).ker)
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum] }
    have hbij : Function.Bijective σ :=
      ⟨by refine cr7_injective K (∀ j : (Option OrdDirs), K2 j) (sevenPlaneMapB alg J).ker σ ?_; intro x hx; funext g; apply Subtype.ext; apply Subtype.ext; funext j
          by_cases hj : grp2 j = g
          · have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) j
            simp only [σ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Finset.sum_apply] at h0
            rw [Finset.sum_eq_single g (fun h _ hne' => (x h).2 j (by rw [hj]; exact hne'.symm)) (by simp)] at h0
            exact h0
          · exact (x g).2 j hj,
       by rw [← LinearMap.range_eq_top, ← hK2_sup]; apply le_antisymm
          · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem g (x g).2
          · apply iSup_le; intro g v hv
            refine ⟨fun h => if hh : h = g then hh ▸ ⟨v, hv⟩ else 0, ?_⟩
            change ∑ h : Option OrdDirs, _ = v
            rw [Finset.sum_eq_single g (fun h _ hne' => by simp [hne']) (by simp)]; simp⟩
    have heq := (LinearEquiv.ofBijective σ hbij).finrank_eq
    exact (cr7_dimension K (Option OrdDirs) (fun g => K2 g)).symm.trans (heq.trans hkerB5)
  have hB2_card_dim (g : Option OrdDirs) : (J2 g).card = finrank K (B2 g) + finrank K (K2 g) := by
    let ev : (J2 g → K) →ₗ[K] CR7Mat K := Fintype.linearCombination K (fun j : J2 g => alg.V j.1.1)
    have hrng : ev.range = B2 g := Fintype.range_linearCombination K _
    let ext0 : ev.ker →ₗ[K] K2 g := {
      toFun := fun c => ⟨⟨fun j => if hj : j ∈ J2 g then c.1 ⟨j, hj⟩ else 0, by
        have h0 : ∑ j : J, (if hj : j ∈ J2 g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 = 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => j ∈ J2 g)]
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => j ∉ J2 g),
              (if hj : j ∈ J2 g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1 = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_coe_sort (J2 g) (fun j => (if hj : j ∈ J2 g then c.1 ⟨j, hj⟩ else 0) • alg.V j.1)]
          have h1 : ∑ j : J2 g, (if hj : j.1 ∈ J2 g then c.1 ⟨j.1, hj⟩ else 0) • alg.V j.1.1 =
              ∑ j : J2 g, c.1 j • alg.V j.1.1 := Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]
          rw [h1]; exact LinearMap.mem_ker.mp c.2
        rw [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply]; convert h0⟩,
        fun j hj => by simp [show j ∉ J2 g from fun hm => hj (Finset.mem_filter.mp hm).2]⟩
      map_add' := fun c1 c2 => by
        apply Subtype.ext; apply Subtype.ext; funext j
        change (if hj : j ∈ J2 g then (c1 + c2).1 ⟨j, hj⟩ else 0) =
          (if hj : j ∈ J2 g then c1.1 ⟨j, hj⟩ else 0) + (if hj : j ∈ J2 g then c2.1 ⟨j, hj⟩ else 0)
        by_cases hj : j ∈ J2 g
        · rw [dif_pos hj, dif_pos hj, dif_pos hj]; exact congrFun (Submodule.coe_add c1 c2) ⟨j, hj⟩
        · rw [dif_neg hj, dif_neg hj, dif_neg hj, add_zero]
      map_smul' := fun r c => by
        apply Subtype.ext; apply Subtype.ext; funext j
        change (if hj : j ∈ J2 g then (r • c).1 ⟨j, hj⟩ else 0) =
          r • (if hj : j ∈ J2 g then c.1 ⟨j, hj⟩ else 0)
        by_cases hj : j ∈ J2 g
        · rw [dif_pos hj, dif_pos hj]; exact congrFun (Submodule.coe_smul r c) ⟨j, hj⟩
        · rw [dif_neg hj, dif_neg hj, smul_zero] }
    have hbij : Function.Bijective ext0 :=
      ⟨fun _ _ h => Subtype.ext (funext fun ⟨j, hj⟩ => by
        simpa [ext0, hj] using congrFun (congrArg (fun x : K2 g => x.1.1) h) j),
       fun q => ⟨⟨fun j => q.1.1 j.1, by
         rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
         have h0 : ∑ j : J, q.1.1 j • alg.V j.1 = 0 := by
           have hq : q.1.1 ∈ (sevenPlaneMapB alg J).ker := q.1.2
           simp only [LinearMap.mem_ker, sevenPlaneMapB, Fintype.linearCombination_apply] at hq
           convert hq
         rw [← h0]; symm
         rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : J => grp2 j = g)]
         have h2 : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp2 j = g), q.1.1 j • alg.V j.1 = 0 :=
           Finset.sum_eq_zero fun j hj => by rw [q.2 j (Finset.mem_filter.mp hj).2, zero_smul]
         rw [h2, add_zero]
         have hfilt : Finset.univ.filter (fun j : J => grp2 j = g) = J2 g := rfl
         rw [hfilt]; exact (Finset.sum_coe_sort (J2 g) (fun j => q.1.1 j • alg.V j.1)).symm⟩,
         by apply Subtype.ext; apply Subtype.ext; funext j
            dsimp only [ext0, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hj : j ∈ J2 g
            · rw [dif_pos hj]
            · have hne' : grp2 j ≠ g := fun heq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
              rw [dif_neg hj, q.2 j hne']⟩⟩
    have hrn := ev.finrank_range_add_finrank_ker
    rw [hrng, (LinearEquiv.ofBijective ext0 hbij).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn; omega
  have hB2_sum9 : (∑ g : Option OrdDirs, finrank K (B2 g)) = 9 := by
    have hsum_card : (∑ g : Option OrdDirs, (J2 g).card) = 14 := by have h := sum_card_fiber_eq_card_cr7 grp2; rwa [hJ14] at h
    have hadd : (∑ g : Option OrdDirs, (J2 g).card) = (∑ g : Option OrdDirs, finrank K (B2 g)) + (∑ g : Option OrdDirs, finrank K (K2 g)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => hB2_card_dim g
    rw [hsum_card, hK2_sum5] at hadd; omega
  have hB2_sup : (⨆ g : Option OrdDirs, B2 g) = ⊤ := by
    have htop : (sevenPlaneMapB alg J).range = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hB9, Module.finrank_matrix, Fintype.card_fin]; norm_num)
    rw [← htop]; apply le_antisymm (le_top.trans (by rw [htop]))
    rintro _ ⟨c, rfl⟩; rw [sevenPlaneMapB, Fintype.linearCombination_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem (grp2 j)
      (Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, rfl⟩))
  obtain ⟨P2, hP2_mem, hP2_sum, hP2_self, hP2_orth⟩ :=
    exists_direct_sum_projections_cr7 B2 hB2_sup (by rw [hB2_sum9, Module.finrank_matrix, Fintype.card_fin]; norm_num)
  -- Outer-row formula for ordinary groups `h : OrdDirs`: `P2 (some h) (vecMulVec y f) = (h.1 ⬝ᵥ y) • L_ord h f`!
  let L_ord : OrdDirs → (CR7Vec K →ₗ[K] CR7Mat K) := fun h => {
    toFun := fun f => ∑ j : J2 (some h), (γ j.1.1 * trace (alg.W j.1.1 * vecMulVec x_star f)) • alg.V j.1.1
    map_add' := fun f1 f2 => by
      simp only [vecMulVec_add_cr7, Matrix.mul_add, trace_add, mul_add, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r f => by
      simp only [vecMulVec_smul_cr7, Matrix.mul_smul, trace_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl; intro j _; congr 1; ring }
  have hP2_ord_outer (h : OrdDirs) (y f : CR7Vec K) : P2 (some h) (vecMulVec y f) = (h.1 ⬝ᵥ y) • L_ord h f := by
    have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_star f) (vecMulVec y x₀)
    change vecMulVec y x₀ * vecMulVec x_star f =
      ∑ i : I, (trace (alg.W i * vecMulVec x_star f) * trace (alg.U i * vecMulVec y x₀)) • alg.V i at hrot
    have hlhs : vecMulVec y x₀ * vecMulVec x_star f = vecMulVec y f := by
      rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, dotProduct_comm, hx_star, one_smul]
    rw [hlhs] at hrot
    have h1 := congrArg (P2 (some h)) hrot; rw [map_sum] at h1; rw [h1]
    have hsumJ : (∑ i : I, P2 (some h) ((trace (alg.W i * vecMulVec x_star f) *
        trace (alg.U i * vecMulVec y x₀)) • alg.V i)) =
        ∑ j : J, P2 (some h) ((trace (alg.W j.1 * vecMulVec x_star f) *
          trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) := by
      apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
      intro i hiJ
      have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr (not_not.mp hiJ)
      have htrU : trace (alg.U i * vecMulVec y x₀) = 0 := by
        rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hxU, zero_dotProduct]
      rw [htrU, mul_zero, zero_smul, map_zero]
    rw [hsumJ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => grp2 j = some h)]
    have hnot : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ grp2 j = some h),
        P2 (some h) ((trace (alg.W j.1 * vecMulVec x_star f) *
          trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hmem : alg.V j.1 ∈ B2 (grp2 j) :=
          Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, rfl⟩
        rw [map_smul, hP2_orth (some h) (grp2 j) (Ne.symm (Finset.mem_filter.mp hj).2) _ hmem, smul_zero]
    rw [hnot, add_zero]
    change (∑ j ∈ J2 (some h), P2 (some h) ((trace (alg.W j.1 * vecMulVec x_star f) *
      trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1)) = _
    rw [← Finset.sum_coe_sort (J2 (some h))]
    simp only [L_ord, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hαj : α j.1.1 = h.1 := by
      have hj := (Finset.mem_filter.mp j.2).2
      dsimp only [grp2] at hj
      by_cases heq : lam_Y j.1 = b_ex.1
      · rw [dif_pos heq] at hj; cases hj
      · rw [dif_neg heq] at hj; exact congrArg Subtype.val (Option.some.inj hj)
    have htrU : trace (alg.U j.1.1 * vecMulVec y x₀) = γ j.1.1 * (h.1 ⬝ᵥ y) := by
      rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hU_outer j.1.1 j.1.2, hαj,
        smul_dotProduct, smul_eq_mul, dotProduct_comm]
    rw [map_smul, hP2_self (some h) _ (Submodule.subset_span ⟨j, rfl⟩), htrU, smul_smul]
    congr 1; ring
  have hLord_rng (h : OrdDirs) : (L_ord h).range = B2 (some h) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro b hb
      have hb_eq : b = ∑ r : Fin 3, ∑ c : Fin 3, b r c • vecMulVec (Pi.single r 1) (Pi.single c 1) := by
        ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
      rw [← hP2_self (some h) b hb, hb_eq, map_sum]
      refine Submodule.sum_mem _ fun r _ => by
        rw [map_sum]; refine Submodule.sum_mem _ fun c _ => by
          rw [map_smul, hP2_ord_outer]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨Pi.single c 1, rfl⟩)
  have hr_ord_le3 (h : OrdDirs) : finrank K (B2 (some h)) ≤ 3 := by
    rw [← hLord_rng h]; have hh := (L_ord h).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh; omega
  -- Kill `K2 (some h) ≠ ⊥` for every ordinary group `h : OrdDirs` (`r_h = 3`, `d_h ≤ 2`, `|h| ≤ 5`, `14 - |h| ≥ 9 > 8`)!
  have hK2_ord_bot (h : OrdDirs) : K2 (some h) = ⊥ := by
    by_contra hne'
    -- Every `q ∈ K2 (some h)` lies in `Q_sub` (since `j ∈ J2 (some h) ⇒ lam_Y j ≠ b_ex.1`, and `hord_K_in_Q`!)
    have hK2h_in_Q (q : K2 (some h)) : q.1.1 ∈ Q_sub := by
      -- Split `q` across `b : BlkVals` (`q` is in `K_blk b`? Better: `q` vanishes on `G_ex`, so in `K_blk` split `b_ex` component = 0!)
      -- Actually ALL `j ∈ J2 (some h)` have the SAME `α j.1 = h.1`, hence the SAME `lam_Y j = h.1 ⬝ᵥ y₁ ≠ b_ex.1`!!
      obtain ⟨j₀, hj₀O, hj₀α⟩ := Finset.mem_image.mp h.2
      have hlam_ne : lam_Y j₀ ≠ b_ex.1 := (Finset.mem_filter.mp hj₀O).2
      let b0 : BlkVals := ⟨lam_Y j₀, Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, rfl⟩⟩
      have hb0_ne : b0 ≠ b_ex := fun heq => hlam_ne (congrArg Subtype.val heq)
      apply hord_K_in_Q b0 hb0_ne ⟨q.1, fun j hj => ?_⟩
      apply q.2 j; intro heq
      dsimp only [grp2] at heq
      by_cases h1 : lam_Y j = b_ex.1
      · rw [dif_pos h1] at heq; cases heq
      · rw [dif_neg h1] at heq
        have hαeq : α j.1 = h.1 := congrArg Subtype.val (Option.some.inj heq)
        exact hj (by show α j.1 ⬝ᵥ y₁ = α j₀.1 ⬝ᵥ y₁; rw [hαeq, hj₀α])
    let qEquiv : Q_rep ≃ₗ[K] Q_sub :=
      LinearEquiv.ofBijective (qRep.codRestrict Q_sub fun C => ⟨C, rfl⟩)
        ⟨fun _ _ h' => hqRep_inj (congrArg Subtype.val h'), fun ⟨_, C, rfl⟩ => ⟨C, rfl⟩⟩
    let U_h : Submodule K (CR7Mat K) := {
      carrier := {C | C ∈ Q_rep ∧ ∀ j : J, grp2 j ≠ some h → trace (alg.W j.1 * C) = 0}
      zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => by simp⟩
      add_mem' := fun h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, fun j hj => by rw [Matrix.mul_add, trace_add, h1.2 j hj, h2.2 j hj, add_zero]⟩
      smul_mem' := fun c _ h1 => ⟨Submodule.smul_mem _ c h1.1, fun j hj => by rw [Matrix.mul_smul, trace_smul, h1.2 j hj, smul_zero]⟩ }
    have hUh_dim : finrank K U_h = finrank K (K2 (some h)) := by
      let φ : K2 (some h) →ₗ[K] U_h := {
        toFun := fun q => ⟨(qEquiv.symm ⟨q.1.1, hK2h_in_Q q⟩).1, ⟨(qEquiv.symm ⟨q.1.1, hK2h_in_Q q⟩).2, fun j hj => by
          have h1 : qRep (qEquiv.symm ⟨q.1.1, hK2h_in_Q q⟩) j = q.1.1 j :=
            congrFun (congrArg Subtype.val (qEquiv.apply_symm_apply ⟨q.1.1, hK2h_in_Q q⟩)) j
          rw [q.2 j hj] at h1; exact (mul_eq_zero.mp h1).resolve_left (hγ_nz j.1 j.2)⟩⟩
        map_add' := fun q1 q2 => by
          apply Subtype.ext; change (qEquiv.symm _).1 = (qEquiv.symm _).1 + (qEquiv.symm _).1
          have : (⟨(q1 + q2).1.1, hK2h_in_Q (q1 + q2)⟩ : Q_sub) = ⟨q1.1.1, hK2h_in_Q q1⟩ + ⟨q2.1.1, hK2h_in_Q q2⟩ := rfl
          rw [this, map_add]; rfl
        map_smul' := fun r q => by
          apply Subtype.ext; change (qEquiv.symm _).1 = r • (qEquiv.symm _).1
          have : (⟨(r • q).1.1, hK2h_in_Q (r • q)⟩ : Q_sub) = r • ⟨q.1.1, hK2h_in_Q q⟩ := rfl
          rw [this, map_smul]; rfl }
      have hbij : Function.Bijective φ :=
        ⟨fun q1 q2 heq => by
          have h1 := congrArg (fun x : U_h => (⟨x.1, x.2.1⟩ : Q_rep)) heq
          have h2 := qEquiv.symm.injective h1
          exact Subtype.ext (Subtype.ext (congrArg (fun x : Q_sub => x.1) h2)),
         fun ⟨C, hCQ, hCvan⟩ => by
          let q0 : K2 (some h) := ⟨⟨qRep ⟨C, hCQ⟩, hQ_le_kerB ⟨⟨C, hCQ⟩, rfl⟩⟩, fun j hj => by
            change γ j.1 * trace (alg.W j.1 * C) = 0; rw [hCvan j hj, mul_zero]⟩
          refine ⟨q0, Subtype.ext ?_⟩
          have h1 : qEquiv.symm ⟨q0.1.1, hK2h_in_Q q0⟩ = ⟨C, hCQ⟩ := qEquiv.injective (by rw [qEquiv.apply_symm_apply]; rfl)
          exact congrArg (fun x : Q_rep => x.1) h1⟩
      exact (LinearEquiv.ofBijective φ hbij).finrank_eq.symm
    have hUh_AC (C : CR7Mat K) (hC : C ∈ U_h) (A : CR7Mat K) : A * C ∈ P ⊔ B2 (some h) := by
      have hrot := alg.rotate.rotate.exact_formula C A
      change A * C = ∑ i : I, (trace (alg.W i * C) * trace (alg.U i * A)) • alg.V i at hrot
      rw [hrot]; refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hiG : i ∈ G
      · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiG, rfl⟩))
      · by_cases hgr : grp2 ⟨i, hiG⟩ = some h
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩⟩, rfl⟩))
        · rw [hC.2 ⟨i, hiG⟩ hgr, zero_mul, zero_smul]; exact Submodule.zero_mem _
    have hbd := hmodP_support_bound (B2 (some h)) (by have := hr_ord_le3 h; omega) U_h (fun _ h1 => h1.1) hUh_AC
    have hUh_ne : U_h ≠ ⊥ := fun hb => hne' (Submodule.finrank_eq_zero.mp (by rw [← hUh_dim, hb, finrank_bot]))
    have hr3 : finrank K (B2 (some h)) = 3 := by have := hr_ord_le3 h; have := hbd.1 hUh_ne; omega
    have hJh_le5 : (J2 (some h)).card ≤ 5 := by have := hB2_card_dim (some h); have := hbd.2.1; omega
    -- Since `r_h = 3`, `L_ord h` is injective, so `P2 (some h) M = L_ord h (h.1 ᵥ* M)`,
    -- placing ALL `14 - |h| ≥ 9` labels in `J \ J2 (some h)` into the B-plane `coordinateHyperplane h.1`, contradicting `≤ 8`!
    have hLh_inj : Function.Injective (L_ord h) := by
      have hh := (L_ord h).finrank_range_add_finrank_ker
      rw [hLord_rng h, hr3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
    have hP2_eq_L (M : CR7Mat K) : P2 (some h) M = L_ord h (h.1 ᵥ* M) := by
      have hM : M = ∑ r : Fin 3, vecMulVec (Pi.single r 1) (M r) := by
        ext i j; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]
      conv_lhs => rw [hM, map_sum]
      have hsum : (∑ r : Fin 3, P2 (some h) (vecMulVec (Pi.single r 1) (M r))) =
          L_ord h (∑ r : Fin 3, h.1 r • M r) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun r _ => by rw [hP2_ord_outer, dotProduct_single, mul_one, map_smul]
      rw [hsum]; congr 1; try (ext c; simp [Matrix.vecMul, dotProduct, Finset.sum_apply])
    have hh_ne : h.1 ≠ 0 := fun hz => by
      obtain ⟨j₀, _, hj₀α⟩ := Finset.mem_image.mp h.2
      have h1 := hα_y₀ j₀.1 j₀.2; rw [hj₀α, hz, zero_dotProduct] at h1; exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
    let F_B : Submodule K (CR7Vec K) := coordinateHyperplane h.1
    have hFB2 : finrank K F_B = 2 := by
      have hh := finrank_coordinateHyperplane_add_one h.1 hh_ne
      rw [Fintype.card_fin] at hh; change finrank K F_B + 1 = 3 at hh; omega
    let S_out : Set I := {i : I | ∃ hi : i ∈ J, grp2 ⟨i, hi⟩ ≠ some h}
    have hSout_sub : S_out ⊆ {i : I | (alg.rotate.U i).transpose ∈ matricesInto (S := Fin 3) F_B} := by
      rintro i ⟨hiJ, hne''⟩
      have hP0 : P2 (some h) (alg.V i) = 0 :=
        hP2_orth (some h) (grp2 ⟨i, hiJ⟩) hne''.symm _
          (Submodule.subset_span ⟨⟨⟨i, hiJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
      rw [hP2_eq_L] at hP0
      have hhv0 : h.1 ᵥ* alg.V i = 0 := hLh_inj (hP0.trans (map_zero (L_ord h)).symm)
      apply (mem_matricesInto F_B _).mpr; rintro _ ⟨v, rfl⟩
      rw [Matrix.vecMulLinear_apply, vecMul_transpose]
      change h.1 ⬝ᵥ (alg.V i *ᵥ v) = 0; rw [Matrix.dotProduct_mulVec, hhv0, zero_dotProduct]
    have hSout_card : S_out.ncard = 14 - (J2 (some h)).card := by
      have hadd := card_filter_add_card_filter_not_cr7 (fun j : J => grp2 j = some h)
      rw [hJ14] at hadd
      have heq : S_out = Subtype.val '' ((Finset.univ.filter (fun j : J => ¬ grp2 j = some h) : Finset J) : Set J) := by
        ext i; simp [S_out]
      rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]; dsimp only [J2]; omega
    have hle8 := (Set.ncard_le_ncard hSout_sub (Set.toFinite _)).trans
      (alg.rotate.plane_card_le_eight_unconditional hl F_B hFB2)
    omega
  -- THEREFORE `K2 none` has dim 5 (`Q_sub` is supported 100% in `G_ex`), every `j ∈ O_fin` has `alg.W j ∈ rowLine x₀` (`O_fin.card ≤ 4`),
  -- and `y_* := y₁ - b_ex.1 • y₀` satisfies `fixedColumnSpace y_* ≤ B_O := ⨆ h, B2 (some h)` (`3 ≤ finrank B_O`, `r_G ≤ 6`, `|G_ex| ∈ {10, 11}`)!
  have hK2_none5 : finrank K (K2 none) = 5 := by
    have hsum_ord : ∑ h : OrdDirs, finrank K (K2 (some h)) = 0 :=
      Finset.sum_eq_zero fun h _ => by rw [hK2_ord_bot h, finrank_bot]
    rw [Fintype.sum_option, hsum_ord, add_zero] at hK2_sum5; exact hK2_sum5
  have hGex_eq : J2 none = G_ex := by ext j; simp [J2, G_ex, grp2]
  have hGex_card : G_ex.card = finrank K (B2 none) + 5 := by rw [← hGex_eq, hB2_card_dim none, hK2_none5]
  have hK2_none_top : K2 none = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hK2_none5, hkerB5])
  have hO_W_in_rowLine (j : J) (hjO : j ∈ O_fin) : alg.W j.1 ∈ rowLineCR7 x₀ := by
    have hj_ne : grp2 j ≠ none := by
      have hne' := (Finset.mem_filter.mp hjO).2; simp [grp2, hne']
    have hkill_Cold (C : CR7Mat K) (hC : C ∈ oldOutSubspace x₀) : trace (alg.W j.1 * C) = 0 := by
      rw [← hQrep_sup] at hC
      obtain ⟨CQ, hCQ, CT, hCT, rfl⟩ := Submodule.mem_sup.mp hC
      rw [Matrix.mul_add, trace_add]
      have hT0 : trace (alg.W j.1 * CT) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hCT j.1 j.2
      have hQ0 : qRep ⟨CQ, hCQ⟩ j = 0 := by
        have hmem : (⟨qRep ⟨CQ, hCQ⟩, hQ_le_kerB ⟨⟨CQ, hCQ⟩, rfl⟩⟩ : (sevenPlaneMapB alg J).ker) ∈ K2 none := by
          rw [hK2_none_top]; exact Submodule.mem_top
        exact hmem j hj_ne
      have hCQ0 : trace (alg.W j.1 * CQ) = 0 := (mul_eq_zero.mp hQ0).resolve_left (hγ_nz j.1 j.2)
      rw [hCQ0, hT0, add_zero]
    -- Since `trace (alg.W j.1 * C) = 0` for all `C ∈ oldOutSubspace x₀`, `alg.W j.1 = vecMulVec (alg.W j.1 *ᵥ x_star) x₀`!
    refine ⟨alg.W j.1 *ᵥ x_star, ?_⟩
    ext r c
    have hC_old : vecMulVec (Pi.single c 1 - x₀ c • x_star) (Pi.single r 1) ∈ oldOutSubspace x₀ := by
      change x₀ ᵥ* vecMulVec (Pi.single c 1 - x₀ c • x_star) (Pi.single r 1) = 0
      rw [vecMul_vecMulVec_cr7, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, dotProduct_comm x₀ x_star, hx_star,
        smul_eq_mul, mul_one, sub_self, zero_smul]
    have h0 := hkill_Cold _ hC_old
    rw [trace_mul_vecMulVec_cr7, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      single_dotProduct, one_mul, single_dotProduct, one_mul, Matrix.mulVec_single_one] at h0
    have heq := sub_eq_zero.mp h0
    simpa [vecMulVec_apply, smul_eq_mul, mul_comm] using heq.symm
  have hOfin_le4 : O_fin.card ≤ 4 := by
    let O_I : Set I := Subtype.val '' (O_fin : Set J)
    have hOI_le4 : O_I.ncard ≤ 4 := by
      apply alg.rotate.rotate.row_class_card_le_four_at_twenty_one (Fintype.card_fin 3)
        (Fintype.card_fin 3) (Fintype.card_fin 3) hl x₀ hx₀_ne O_I
      rintro _ ⟨j, hjO, rfl⟩
      obtain ⟨z, hz⟩ := hO_W_in_rowLine j hjO
      apply (mem_matricesInto (Submodule.span K {x₀}) _).mpr; rintro _ ⟨u, rfl⟩
      change u ᵥ* alg.W j.1 ∈ Submodule.span K {x₀}
      rw [← hz]; change u ᵥ* vecMulVec z x₀ ∈ Submodule.span K {x₀}
      rw [vecMul_vecMulVec_cr7]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hOI_le4
  have hGex_add_O : G_ex.card + O_fin.card = 14 := by
    have h := card_filter_add_card_filter_not_cr7 (fun j : J => lam_Y j = b_ex.1)
    rwa [hJ14] at h
  -- Define `y_* := y₁ - b_ex.1 • y₀ ≠ 0`: `α j ⬝ᵥ y_* = 0` on `G_ex` and `≠ 0` on `O_fin`, so `fixedColumnSpace y_* ≤ B_O`!
  let y_star : CR7Vec K := y₁ - b_ex.1 • y₀
  have hy_star_ne : y_star ≠ 0 := fun hz => hy1_not (Submodule.mem_span_singleton.mpr ⟨b_ex.1, (sub_eq_zero.mp hz).symm⟩)
  have hα_ystar (j : J) : α j.1 ⬝ᵥ y_star = lam_Y j - b_ex.1 := by
    simp only [y_star, lam_Y, dotProduct_sub, dotProduct_smul, hα_y₀ j.1 j.2, smul_eq_mul, mul_one]
  let B_O : Submodule K (CR7Mat K) := ⨆ h : OrdDirs, B2 (some h)
  have hBO_dim : finrank K B_O = ∑ h : OrdDirs, finrank K (B2 (some h)) := by
    let σO : (∀ h : OrdDirs, B2 (some h)) →ₗ[K] B_O := {
      toFun := fun x => ⟨∑ h : OrdDirs, (x h : CR7Mat K), Submodule.sum_mem _ fun h _ => Submodule.mem_iSup_of_mem h (x h).2⟩
      map_add' := fun x y => by apply Subtype.ext; simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by apply Subtype.ext; simp [Finset.smul_sum] }
    have hbij : Function.Bijective σO :=
      ⟨fun x y hxy => by
        funext h; apply Subtype.ext
        have h1 := congrArg (P2 (some h)) (congrArg Subtype.val hxy)
        simp only [σO, LinearMap.coe_mk, AddHom.coe_mk, map_sum] at h1
        rw [Finset.sum_eq_single h (fun k _ hk => hP2_orth (some h) (some k) (fun heq => hk (Option.some.inj heq).symm) _ (x k).2) (by simp),
            Finset.sum_eq_single h (fun k _ hk => hP2_orth (some h) (some k) (fun heq => hk (Option.some.inj heq).symm) _ (y k).2) (by simp),
            hP2_self (some h) _ (x h).2, hP2_self (some h) _ (y h).2] at h1
        exact h1,
       by rintro ⟨M, hM⟩
          have hle : B_O ≤ σO.range.map B_O.subtype := by
            apply iSup_le; intro h b hb
            refine ⟨⟨b, Submodule.mem_iSup_of_mem h hb⟩, ⟨fun k => if hk : k = h then hk ▸ ⟨b, hb⟩ else 0, ?_⟩, rfl⟩
            apply Subtype.ext; change ∑ k : OrdDirs, _ = b
            rw [Finset.sum_eq_single h (fun k _ hk => by simp [hk]) (by simp)]; simp
          obtain ⟨⟨M', hM'⟩, hm', heq⟩ := hle hM
          have : (⟨M, hM⟩ : B_O) = ⟨M', hM'⟩ := Subtype.ext heq.symm
          rwa [this]⟩
    have heq := (LinearEquiv.ofBijective σO hbij).finrank_eq
    exact heq.symm.trans (cr7_dimension K OrdDirs (fun g => B2 (some g)))
  have hBG_add_BO : finrank K (B2 none) + finrank K B_O = 9 := by
    rw [Fintype.sum_option] at hB2_sum9; rw [hBO_dim]; exact hB2_sum9
  have hcol_ystar_le_BO : fixedColumnSpace (Q := Fin 3) y_star ≤ B_O := by
    rintro _ ⟨f, rfl⟩; change vecMulVec y_star f ∈ B_O
    have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_star f) (vecMulVec y_star x₀)
    change vecMulVec y_star x₀ * vecMulVec x_star f =
      ∑ i : I, (trace (alg.W i * vecMulVec x_star f) * trace (alg.U i * vecMulVec y_star x₀)) • alg.V i at hrot
    have hlhs : vecMulVec y_star x₀ * vecMulVec x_star f = vecMulVec y_star f := by
      rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, dotProduct_comm, hx_star, one_smul]
    rw [hlhs] at hrot; rw [hrot]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hiG : i ∈ G
    · have htr0 : trace (alg.U i * vecMulVec y_star x₀) = 0 := by
        rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, (hCold_iff (alg.U i)).mpr hiG, zero_dotProduct]
      rw [htr0, mul_zero, zero_smul]; exact Submodule.zero_mem _
    · by_cases hlam : lam_Y ⟨i, hiG⟩ = b_ex.1
      · have htr0 : trace (alg.U i * vecMulVec y_star x₀) = 0 := by
          rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hU_outer i hiG, smul_dotProduct,
            hα_ystar ⟨i, hiG⟩, hlam, sub_self, smul_zero]
        rw [htr0, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · let oh : OrdDirs := ⟨α i, Finset.mem_image.mpr ⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩, rfl⟩⟩
        have hm : (⟨i, hiG⟩ : J) ∈ J2 (some oh) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [grp2, hlam, oh]⟩
        exact Submodule.mem_iSup_of_mem oh (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨i, hiG⟩, hm⟩, rfl⟩))
  have hBO_ge3 : 3 ≤ finrank K B_O := by
    have hm := Submodule.finrank_mono hcol_ystar_le_BO
    rwa [finrank_fixedColumnSpace hy_star_ne, Fintype.card_fin] at hm
  -- Build trace-dual `D_ord h` of `B2 (some h)` and prove every `h : OrdDirs` is a SINGLETON (`r_h = 1, |J2 (some h)| = 1`)
  -- with nonzero generator `vecMulVec h.1 z_h` satisfying `s ⬝ᵥ z_h ≠ 0`!
  let D_ord (h : OrdDirs) : Submodule K (CR7Mat K) := {
    carrier := {M | ∀ g : Option OrdDirs, g ≠ some h → ∀ b ∈ B2 g, trace (M.transpose * b) = 0}
    zero_mem' := fun _ _ _ _ => by simp
    add_mem' := fun h1 h2 g hg b hb => by rw [Matrix.transpose_add, Matrix.add_mul, trace_add, h1 g hg b hb, h2 g hg b hb, add_zero]
    smul_mem' := fun c _ h1 g hg b hb => by rw [Matrix.transpose_smul, Matrix.smul_mul, trace_smul, h1 g hg b hb, smul_zero] }
  let Pd_ord (h : OrdDirs) : CR7Mat K →ₗ[K] CR7Mat K := {
    toFun := fun M => Matrix.of fun r c => trace (M.transpose * P2 (some h) (Matrix.single r c 1))
    map_add' := fun M1 M2 => by ext r c; simp [Matrix.transpose_add, Matrix.add_mul, trace_add]
    map_smul' := fun a M => by ext r c; simp [Matrix.transpose_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply, smul_eq_mul] }
  have hPd_adj (h : OrdDirs) (M b : CR7Mat K) :
      trace ((Pd_ord h M).transpose * b) = trace (M.transpose * P2 (some h) b) := by
    have hb : b = ∑ r : Fin 3, ∑ c : Fin 3, b r c • Matrix.single r c (1 : K) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]
    have hlhs : trace ((Pd_ord h M).transpose * b) = ∑ r : Fin 3, ∑ c : Fin 3, (Pd_ord h M) r c * b r c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]; rw [Finset.sum_comm]
    rw [hlhs]; conv_rhs => rw [hb]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by simp [Pd_ord, mul_comm]
  have hPd_self (h : OrdDirs) (M : CR7Mat K) (hM : M ∈ D_ord h) : Pd_ord h M = M := by
    ext r c
    have h1 := hPd_adj h M (Matrix.single r c 1)
    have h2 : trace (M.transpose * P2 (some h) (Matrix.single r c 1)) = trace (M.transpose * Matrix.single r c 1) := by
      conv_rhs => rw [← hP2_sum (Matrix.single r c 1), Matrix.mul_sum, trace_sum]
      symm; apply Finset.sum_eq_single (some h)
      · intro g _ hne'; exact hM g hne' _ (hP2_mem g _)
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [h2] at h1
    fin_cases r <;> fin_cases c <;>
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, Fin.sum_univ_three] using h1
  have hDord_vec (h : OrdDirs) (M : CR7Mat K) (hM : M ∈ D_ord h) :
      ∃ z : CR7Vec K, M = vecMulVec h.1 z := by
    refine ⟨fun c => trace (M.transpose * L_ord h (Pi.single c 1)), ?_⟩
    ext r c
    have hrc : M r c = trace (M.transpose * vecMulVec (Pi.single r 1) (Pi.single c 1)) := by
      rw [trace_transpose_mul_vecMulVec_cr7, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
    have h1 : trace (M.transpose * vecMulVec (Pi.single r 1) (Pi.single c 1)) =
        h.1 r * trace (M.transpose * L_ord h (Pi.single c 1)) := by
      calc trace (M.transpose * vecMulVec (Pi.single r 1) (Pi.single c 1))
          = trace ((Pd_ord h M).transpose * vecMulVec (Pi.single r 1) (Pi.single c 1)) := by rw [hPd_self h M hM]
        _ = trace (M.transpose * P2 (some h) (vecMulVec (Pi.single r 1) (Pi.single c 1))) := hPd_adj h M _
        _ = trace (M.transpose * ((h.1 ⬝ᵥ Pi.single r 1) • L_ord h (Pi.single c 1))) := by rw [hP2_ord_outer]
        _ = h.1 r * trace (M.transpose * L_ord h (Pi.single c 1)) := by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, dotProduct_single, mul_one]
    rw [hrc, h1, vecMulVec_apply]
  have hDord_dim (h : OrdDirs) : finrank K (D_ord h) = finrank K (B2 (some h)) := by
    -- `D_ord h` is the trace-orthogonal complement of `⨆ g ≠ some h, B2 g` (dim `9 - finrank (B2 (some h))`)!
    let S_ne : Submodule K (CR7Mat K) := ⨆ g : {g : Option OrdDirs // g ≠ some h}, B2 g.1
    have hsup : S_ne ⊔ B2 (some h) = ⊤ := by
      rw [← hB2_sup]; apply le_antisymm (le_top.trans (by rw [hB2_sup]))
      apply iSup_le; intro g
      by_cases hg : g = some h
      · rw [hg]; exact le_sup_right
      · exact (le_iSup (fun x : {g : Option OrdDirs // g ≠ some h} => B2 x.1) ⟨g, hg⟩).trans le_sup_left
    have hdisj : S_ne ⊓ B2 (some h) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro M ⟨hM1, hM2⟩
      have hP0 : P2 (some h) M = 0 := by
        have hle : S_ne ≤ (P2 (some h)).ker := iSup_le fun ⟨g, hg⟩ b hb => hP2_orth (some h) g hg.symm b hb
        exact hle hM1
      rwa [hP2_self (some h) M hM2] at hP0
    have hSne_dim : finrank K S_ne + finrank K (B2 (some h)) = 9 := by
      have hs' := Submodule.finrank_sup_add_finrank_inf_eq S_ne (B2 (some h))
      rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hs'; exact hs'.symm
    let φ : CR7Mat K →ₗ[K] (S_ne →ₗ[K] K) := {
      toFun := fun M => {
        toFun := fun b => trace (M.transpose * b.1)
        map_add' := fun b1 b2 => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun c b => by simp [Matrix.mul_smul, trace_smul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun M1 M2 => by ext b; simp [Matrix.transpose_add, Matrix.add_mul, trace_add]
      map_smul' := fun c M => by ext b; simp [Matrix.transpose_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply, smul_eq_mul] }
    have hker_eq : φ.ker = D_ord h := by
      ext M; constructor
      · intro hM g hg b hb
        exact LinearMap.congr_fun hM ⟨b, Submodule.mem_iSup_of_mem ⟨g, hg⟩ hb⟩
      · intro hM; ext ⟨b, hb⟩
        have hle : S_ne ≤ {
          carrier := {X | trace (M.transpose * X) = 0}
          zero_mem' := by simp
          add_mem' := fun h1 h2 => by change trace (M.transpose * (_ + _)) = 0; rw [Matrix.mul_add, trace_add, h1, h2, add_zero]
          smul_mem' := fun c _ h1 => by change trace (M.transpose * (_ • _)) = 0; rw [Matrix.mul_smul, trace_smul, h1, smul_zero] } :=
          iSup_le fun ⟨g, hg⟩ X hX => hM g hg X hX
        exact hle hb
    have hsurj : Function.Surjective φ := by
      intro ψ
      obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl S_ne
      let ψ_ext : CR7Mat K →ₗ[K] K := ψ.comp (Submodule.projectionOnto S_ne Wc hWc)
      refine ⟨Matrix.of fun r c => ψ_ext (Matrix.single r c 1), ?_⟩
      ext ⟨b, hb⟩
      have hb_eq : b = ∑ r : Fin 3, ∑ c : Fin 3, b r c • Matrix.single r c (1 : K) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]
      change trace ((Matrix.of fun r c => ψ_ext (Matrix.single r c 1)).transpose * b) = ψ ⟨b, hb⟩
      have hlhs : trace ((Matrix.of fun r c => ψ_ext (Matrix.single r c 1)).transpose * b) = ψ_ext b := by
        conv_rhs => rw [hb_eq, map_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      have hp : S_ne.projectionOnto Wc hWc b = ⟨b, hb⟩ :=
        S_ne.projectionOnto_apply_left hWc ⟨b, hb⟩
      rw [hlhs]; dsimp only [ψ_ext, LinearMap.comp_apply]; rw [hp]
    have hrn := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap, finrank_self, mul_one,
      hker_eq, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hrn
    omega
  -- Prove `∀ h : OrdDirs, ∀ z, vecMulVec h.1 z ∈ D_ord h → s ⬝ᵥ z = 0 → z = 0`!
  -- Therefore `finrank (B2 (some h)) = 1`, `(J2 (some h)).card = 1`, AND `∃ z_h, s ⬝ᵥ z_h ≠ 0 ∧ vecMulVec h.1 z_h ∈ D_ord h`!
  have hDord_no_ker_s (h : OrdDirs) (z : CR7Vec K) (hzD : vecMulVec h.1 z ∈ D_ord h) (hzs : s ⬝ᵥ z = 0) :
      z = 0 := by
    by_contra hz0
    obtain ⟨f_z, hfz⟩ := exists_dotProduct_eq_one z hz0
    have hrot := alg.rotate.exact_formula (vecMulVec z h.1) (vecMulVec x₁ f_z)
    change vecMulVec x₁ f_z * vecMulVec z h.1 =
      ∑ i : I, (trace (alg.V i * vecMulVec z h.1) * trace (alg.W i * vecMulVec x₁ f_z)) • alg.U i at hrot
    have hlhs : vecMulVec x₁ f_z * vecMulVec z h.1 = vecMulVec x₁ h.1 := by
      rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, hfz, one_smul]
    rw [hlhs] at hrot
    have hmem_UL : vecMulVec x₁ h.1 ∈ Submodule.span K (alg.U '' L_set) := by
      rw [hrot]; refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hiG : i ∈ G
      · by_cases hiL : i ∈ L_set
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiL, rfl⟩)
        · have hiN : i ∈ N_set := ⟨hiG, hiL⟩
          obtain ⟨q, hq⟩ := hN_in_Bs i hiN
          have htr0 : trace (alg.V i * vecMulVec z h.1) = 0 := by
            rw [← hq]; change trace (vecMulVec q s * vecMulVec z h.1) = 0
            rw [trace_mul_vecMulVec_cr7, vecMulVec_mulVec_cr7, hzs, zero_smul, dotProduct_zero]
          rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _
      · by_cases hlam : lam_Y ⟨i, hiG⟩ = b_ex.1
        · have htr0 : trace (alg.V i * vecMulVec z h.1) = 0 := by
            have hT : vecMulVec z h.1 = (vecMulVec h.1 z).transpose := by ext r c; simp [vecMulVec_apply, mul_comm]
            rw [hT, Matrix.trace_mul_comm]
            exact hzD none (by simp) (alg.V i)
              (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [grp2, hlam]⟩⟩, rfl⟩)
          rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _
        · obtain ⟨zw, hzw⟩ := hO_W_in_rowLine ⟨i, hiG⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩)
          have htr0 : trace (alg.W i * vecMulVec x₁ f_z) = 0 := by
            rw [← hzw]; change trace (vecMulVec zw x₀ * vecMulVec x₁ f_z) = 0
            rw [trace_mul_vecMulVec_cr7, vecMulVec_mulVec_cr7,
              show x₀ ⬝ᵥ x₁ = 0 from by rw [hF_eq] at hx1F; exact hx1F, zero_smul, dotProduct_zero]
          rw [htr0, mul_zero, zero_smul]; exact Submodule.zero_mem _
    have hmem_UN : vecMulVec x₁ h.1 ∈ Submodule.span K (alg.U '' N_set) := hcol_x1_le_UN ⟨h.1, rfl⟩
    have h0 : vecMulVec x₁ h.1 = 0 := (Submodule.mem_bot K).mp (by rw [← hUN_UL_disj]; exact ⟨hmem_UN, hmem_UL⟩)
    have hh_ne : h.1 ≠ 0 := fun hz => by
      obtain ⟨j₀, _, hj₀α⟩ := Finset.mem_image.mp h.2
      have h1 := hα_y₀ j₀.1 j₀.2; rw [hj₀α, hz, zero_dotProduct] at h1; exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
    obtain ⟨k1, hk1⟩ : ∃ k1, x₁ k1 ≠ 0 := by simpa [funext_iff] using hx1_ne
    obtain ⟨k2, hk2⟩ : ∃ k2, h.1 k2 ≠ 0 := by simpa [funext_iff] using hh_ne
    exact mul_ne_zero hk1 hk2 (congrFun (congrFun h0 k1) k2)
  have hr_ord_eq1 (h : OrdDirs) : finrank K (B2 (some h)) = 1 := by
    have hh_ne : h.1 ≠ 0 := fun hz => by
      obtain ⟨j₀, _, hj₀α⟩ := Finset.mem_image.mp h.2
      have h1 := hα_y₀ j₀.1 j₀.2; rw [hj₀α, hz, zero_dotProduct] at h1; exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
    have hr_pos : 1 ≤ finrank K (B2 (some h)) := by
      obtain ⟨j₀, hj₀O, hj₀α⟩ := Finset.mem_image.mp h.2
      have hlam : lam_Y j₀ ≠ b_ex.1 := (Finset.mem_filter.mp hj₀O).2
      have hoh : grp2 j₀ = some h := by
        dsimp only [grp2]; rw [dif_neg hlam]; exact congrArg some (Subtype.ext hj₀α)
      have hm : j₀ ∈ J2 (some h) := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hoh⟩
      have h1 := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.subset_span ⟨⟨j₀, hm⟩, rfl⟩ : alg.V j₀.1 ∈ B2 (some h)))
      rwa [finrank_span_singleton (V_ne_zero_of_len21_cr7 alg hl j₀.1)] at h1
    let φs : D_ord h →ₗ[K] K := {
      toFun := fun M => s ⬝ᵥ (Classical.choose (hDord_vec h M.1 M.2))
      map_add' := fun M1 M2 => by
        have h1 := Classical.choose_spec (hDord_vec h M1.1 M1.2)
        have h2 := Classical.choose_spec (hDord_vec h M2.1 M2.2)
        have h12 := Classical.choose_spec (hDord_vec h (M1 + M2).1 (M1 + M2).2)
        have hveq : Classical.choose (hDord_vec h (M1 + M2).1 (M1 + M2).2) =
            Classical.choose (hDord_vec h M1.1 M1.2) + Classical.choose (hDord_vec h M2.1 M2.2) :=
          fixedColumnMap_injective hh_ne (by change vecMulVec h.1 _ = vecMulVec h.1 _; rw [← h12, vecMulVec_add_cr7, ← h1, ← h2]; rfl)
        rw [hveq, dotProduct_add]
      map_smul' := fun r M => by
        have h1 := Classical.choose_spec (hDord_vec h M.1 M.2)
        have hr1 := Classical.choose_spec (hDord_vec h (r • M).1 (r • M).2)
        have hveq : Classical.choose (hDord_vec h (r • M).1 (r • M).2) =
            r • Classical.choose (hDord_vec h M.1 M.2) :=
          fixedColumnMap_injective hh_ne (by change vecMulVec h.1 _ = vecMulVec h.1 _; rw [← hr1, vecMulVec_smul_cr7, ← h1]; rfl)
        rw [hveq, dotProduct_smul, RingHom.id_apply, smul_eq_mul] }
    have hinj : Function.Injective φs := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro M hker
      have hz := Classical.choose_spec (hDord_vec h M.1 M.2)
      have hz0 : Classical.choose (hDord_vec h M.1 M.2) = 0 := hDord_no_ker_s h _ (hz ▸ M.2) hker
      apply Subtype.ext; rw [hz, hz0]; ext r c; simp [vecMulVec_apply]
    have hle1 : finrank K (D_ord h) ≤ 1 := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj; rwa [finrank_self] at h1
    rw [hDord_dim h] at hle1; omega
  have hJ2_ord_card1 (h : OrdDirs) : (J2 (some h)).card = 1 := by
    have h1 := hB2_card_dim (some h); rw [hr_ord_eq1 h, hK2_ord_bot h, finrank_bot] at h1; exact h1
  have hOrd_card_eq_BO : Fintype.card OrdDirs = finrank K B_O := by
    rw [hBO_dim]; have h1 : ∑ h : OrdDirs, finrank K (B2 (some h)) = ∑ _h : OrdDirs, 1 :=
      Finset.sum_congr rfl fun h _ => hr_ord_eq1 h
    simpa using h1.symm
  have hOfin_eq_Ord : O_fin.card = Fintype.card OrdDirs := by
    have hsum := sum_card_fiber_eq_card_cr7 grp2
    rw [hJ14, Fintype.sum_option] at hsum
    change (J2 none).card + ∑ x : OrdDirs, (J2 (some x)).card = 14 at hsum
    rw [hGex_eq] at hsum
    have h1 : ∑ h : OrdDirs, (J2 (some h)).card = Fintype.card OrdDirs := by
      simpa using Finset.sum_congr rfl (fun h (_ : h ∈ Finset.univ) => hJ2_ord_card1 h)
    rw [h1] at hsum; omega
  -- Extract unique label `j_ord h : J` and dual vector `z_ord h : CR7Vec K` (`s ⬝ᵥ z_ord h ≠ 0`, `vecMulVec h.1 (z_ord h) ∈ D_ord h`) for each `h : OrdDirs`!
  have hex_ord (h : OrdDirs) :
      ∃ (jh : J) (zh : CR7Vec K), J2 (some h) = {jh} ∧ zh ≠ 0 ∧ s ⬝ᵥ zh ≠ 0 ∧ vecMulVec h.1 zh ∈ D_ord h := by
    obtain ⟨jh, hjh⟩ := Finset.card_eq_one.mp (hJ2_ord_card1 h)
    have hdim1 : finrank K (D_ord h) = 1 := by rw [hDord_dim h, hr_ord_eq1 h]
    have hD_ne : D_ord h ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdim1; omega
    obtain ⟨M, hMD, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_ne
    obtain ⟨zh, rfl⟩ := hDord_vec h M hMD
    have hzh0 : zh ≠ 0 := fun hz => hM0 (by rw [hz]; ext r c; simp [vecMulVec_apply])
    have hszh : s ⬝ᵥ zh ≠ 0 := fun h0 => hzh0 (hDord_no_ker_s h zh hMD h0)
    exact ⟨jh, zh, hjh, hzh0, hszh, hMD⟩
  choose j_ord z_ord hord_spec using hex_ord
  -- §5: Split on `O_fin.card = 4` (`|G_ex| = 10` → `seven_plane_common_input_ten_excluded`) vs `O_fin.card = 3` (`|G_ex| = 11` → `seven_plane_common_input_eleven_excluded`)!
  by_cases hO4 : O_fin.card = 4
  · -- CASE 5A (`|G_ex| = 10`, `|O| = 4`): apply `W59.seven_plane_common_input_ten_excluded`!
    let lam_O : OrdDirs → (CR7Mat K →ₗ[K] K) := fun h => {
      toFun := fun M => trace ((vecMulVec h.1 (z_ord h)).transpose * M)
      map_add' := fun M1 M2 => by rw [Matrix.mul_add, trace_add]
      map_smul' := fun r M => by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply, smul_eq_mul] }
    -- Prove `alg.W (j_ord h).1 ∈ fixedColumnSpace (z_ord h)`!
    have hWh_col (h : OrdDirs) : alg.W (j_ord h).1 ∈ fixedColumnSpace (Q := Fin 3) (z_ord h) := by
      have hh_ne : h.1 ≠ 0 := fun hz => by
        obtain ⟨j₀, _, hj₀α⟩ := Finset.mem_image.mp h.2
        have h1 := hα_y₀ j₀.1 j₀.2; rw [hj₀α, hz, zero_dotProduct] at h1; exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
      obtain ⟨yh, hyh⟩ := exists_dotProduct_eq_one h.1 hh_ne
      let B_h : CR7Mat K := (vecMulVec h.1 (z_ord h)).transpose
      have hBh_eq : B_h = vecMulVec (z_ord h) h.1 := by ext r c; simp [B_h, vecMulVec_apply, mul_comm]
      have hf := alg.exact_formula (vecMulVec yh x₀) B_h
      change B_h * vecMulVec yh x₀ =
        ∑ i : I, (trace (alg.U i * vecMulVec yh x₀) * trace (alg.V i * B_h)) • alg.W i at hf
      have hlhs : B_h * vecMulVec yh x₀ = vecMulVec (z_ord h) x₀ := by
        rw [hBh_eq, vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, dotProduct_comm, hyh, one_smul]
      rw [hlhs] at hf
      have honly : vecMulVec (z_ord h) x₀ =
          (trace (alg.U (j_ord h).1 * vecMulVec yh x₀) * trace (alg.V (j_ord h).1 * B_h)) • alg.W (j_ord h).1 := by
        rw [hf]; apply Finset.sum_eq_single (j_ord h).1
        · intro i _ hi_ne
          by_cases hiG : i ∈ G
          · rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, (hCold_iff (alg.U i)).mpr hiG,
              zero_dotProduct, zero_mul, zero_smul]
          · have hgr_ne : grp2 ⟨i, hiG⟩ ≠ some h := fun hgr => by
              have hm : (⟨i, hiG⟩ : J) ∈ J2 (some h) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩
              rw [(hord_spec h).1, Finset.mem_singleton] at hm
              exact hi_ne (congrArg Subtype.val hm)
            have htr0 : trace (alg.V i * B_h) = 0 := by
              rw [Matrix.trace_mul_comm]
              exact (hord_spec h).2.2.2 (grp2 ⟨i, hiG⟩) hgr_ne (alg.V i)
                (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
            rw [htr0, mul_zero, zero_smul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hsc_ne : trace (alg.U (j_ord h).1 * vecMulVec yh x₀) * trace (alg.V (j_ord h).1 * B_h) ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at honly
        obtain ⟨k1, hk1⟩ : ∃ k1, z_ord h k1 ≠ 0 := by simpa [funext_iff] using (hord_spec h).2.1
        obtain ⟨k2, hk2⟩ : ∃ k2, x₀ k2 ≠ 0 := by simpa [funext_iff] using hx₀_ne
        exact mul_ne_zero hk1 hk2 (congrFun (congrFun honly k1) k2)
      refine ⟨(trace (alg.U (j_ord h).1 * vecMulVec yh x₀) * trace (alg.V (j_ord h).1 * B_h))⁻¹ • x₀, ?_⟩
      change vecMulVec (z_ord h) ((trace (alg.U (j_ord h).1 * vecMulVec yh x₀) * trace (alg.V (j_ord h).1 * B_h))⁻¹ • x₀) = alg.W (j_ord h).1
      rw [vecMulVec_smul_cr7, honly, smul_smul, inv_mul_cancel₀ hsc_ne, one_smul]
    -- Disjoint supports of `lam_O` on `N_set` for non-proportional `z_ord`!
    have hdisj_supp : ∀ h₁ h₂ : OrdDirs, (∀ c : K, z_ord h₁ ≠ c • z_ord h₂) →
        ∀ i ∈ N_set, lam_O h₁ (alg.V i) = 0 ∨ lam_O h₂ (alg.V i) = 0 := by
      intro h₁ h₂ hnp i hiN
      by_contra hboth; push_neg at hboth
      -- Pick `A_i` killing `alg.U k` for all `k ∈ G \ {i}` with `trace (alg.U i * A_i) = 1`!
      let S_rest : Submodule K (CR7Mat K) := Submodule.span K (alg.U '' (G \ {i}))
      have hi_not : alg.U i ∉ S_rest := hN_U_indep_of_rest i hiN
      -- Functional `ψ` killing `S_rest` with `ψ (alg.U i) = 1`:
      let q_i := S_rest.mkQ (alg.U i)
      have hqi_ne : q_i ≠ 0 := fun h0 => hi_not ((Submodule.Quotient.mk_eq_zero S_rest).mp h0)
      obtain ⟨Wc3, hWc3⟩ := Submodule.exists_isCompl (Submodule.span K {q_i})
      let pqi := (Submodule.span K {q_i}).projectionOnto Wc3 hWc3
      let ψ : CR7Mat K →ₗ[K] K := {
        toFun := fun M => Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M)).2)
        map_add' := fun M1 M2 => by
          have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M1)).2)
          have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M2)).2)
          have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (M1 + M2))).2)
          have heq : (pqi (S_rest.mkQ (M1 + M2))).1 = (pqi (S_rest.mkQ M1)).1 + (pqi (S_rest.mkQ M2)).1 := by
            rw [map_add, map_add]; rfl
          have h0 : (Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (M1 + M2))).2) -
              (Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M1)).2) +
                Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M2)).2))) • q_i = 0 := by
            rw [sub_smul, add_smul, h1, h2, h12, heq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hqi_ne)
        map_smul' := fun r M => by
          have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M)).2)
          have hr1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (r • M))).2)
          have heq : (pqi (S_rest.mkQ (r • M))).1 = r • (pqi (S_rest.mkQ M)).1 := by rw [map_smul, map_smul]; rfl
          have h0 : (Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (r • M))).2) -
              r * Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ M)).2)) • q_i = 0 := by
            rw [sub_smul, mul_smul, h1, hr1, heq, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hqi_ne) }
      let A_i : CR7Mat K := Matrix.of fun c r => ψ (Matrix.single r c 1)
      have htrA (M : CR7Mat K) : trace (M * A_i) = ψ M := by
        have hM : M = ∑ r : Fin 3, ∑ c : Fin 3, M r c • Matrix.single r c (1 : K) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]
        conv_rhs => rw [hM, map_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_i, Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
      have hAi_i : trace (alg.U i * A_i) = 1 := by
        rw [htrA]; dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        have hp : pqi (S_rest.mkQ (alg.U i)) = ⟨q_i, Submodule.subset_span rfl⟩ :=
          Submodule.projectionOnto_apply_left hWc3 ⟨q_i, Submodule.subset_span rfl⟩
        let c := Classical.choose (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (alg.U i))).2)
        have h1 : c • q_i = (pqi (S_rest.mkQ (alg.U i))).1 :=
          Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (alg.U i))).2)
        rw [hp] at h1; dsimp only at h1
        have hsub : (c - 1) • q_i = 0 := by rw [sub_smul, one_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hqi_ne)
      have hAi_rest (k : I) (hkG : k ∈ G) (hki : k ≠ i) : trace (alg.U k * A_i) = 0 := by
        rw [htrA]; dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        have h0 : S_rest.mkQ (alg.U k) = 0 := (Submodule.Quotient.mk_eq_zero S_rest).mpr (Submodule.subset_span ⟨k, ⟨hkG, hki⟩, rfl⟩)
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqi (S_rest.mkQ (alg.U k))).2)
        rw [h0, map_zero] at h1; rw [h0, map_zero]
        exact (smul_eq_zero.mp h1).resolve_right hqi_ne
      -- For `h ∈ {h₁, h₂}`, `alg.W i ∈ fixedColumnSpace (z_ord h)`!
      have hWi_in_col (h : OrdDirs) (hlam_ne : lam_O h (alg.V i) ≠ 0) :
          alg.W i ∈ fixedColumnSpace (Q := Fin 3) (z_ord h) := by
        let B_h : CR7Mat K := (vecMulVec h.1 (z_ord h)).transpose
        have hBh_eq : B_h = vecMulVec (z_ord h) h.1 := by ext r c; simp [B_h, vecMulVec_apply, mul_comm]
        have hf := alg.exact_formula A_i B_h
        change B_h * A_i = ∑ k : I, (trace (alg.U k * A_i) * trace (alg.V k * B_h)) • alg.W k at hf
        have hsum_pair : B_h * A_i =
            (lam_O h (alg.V i)) • alg.W i +
              (trace (alg.U (j_ord h).1 * A_i) * trace (alg.V (j_ord h).1 * B_h)) • alg.W (j_ord h).1 := by
          have hi_ne_jh : i ≠ (j_ord h).1 := fun heq => (j_ord h).2 (heq ▸ hN_sub hiN)
          rw [hf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨hi_ne_jh.symm, Finset.mem_univ (j_ord h).1⟩)]
          have hzero : ∑ k ∈ (Finset.univ.erase i).erase (j_ord h).1,
              (trace (alg.U k * A_i) * trace (alg.V k * B_h)) • alg.W k = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            have hk_jh : k ≠ (j_ord h).1 := (Finset.mem_erase.mp hk).1
            have hk_i : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            by_cases hkG : k ∈ G
            · rw [hAi_rest k hkG hk_i, zero_mul, zero_smul]
            · have hgr_ne : grp2 ⟨k, hkG⟩ ≠ some h := fun hgr => by
                have hm : (⟨k, hkG⟩ : J) ∈ J2 (some h) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgr⟩
                rw [(hord_spec h).1, Finset.mem_singleton] at hm
                exact hk_jh (congrArg Subtype.val hm)
              have htr0 : trace (alg.V k * B_h) = 0 := by
                rw [Matrix.trace_mul_comm]
                exact (hord_spec h).2.2.2 (grp2 ⟨k, hkG⟩) hgr_ne (alg.V k)
                  (Submodule.subset_span ⟨⟨⟨k, hkG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, rfl⟩)
              rw [htr0, mul_zero, zero_smul]
          rw [hzero, add_zero, hAi_i, one_mul, Matrix.trace_mul_comm]; rfl
        have hBA_mem : B_h * A_i ∈ fixedColumnSpace (Q := Fin 3) (z_ord h) :=
          ⟨h.1 ᵥ* A_i, by change vecMulVec (z_ord h) (h.1 ᵥ* A_i) = B_h * A_i; rw [hBh_eq, vecMulVec_mul_cr7]⟩
        have hsub : (lam_O h (alg.V i)) • alg.W i ∈ fixedColumnSpace (Q := Fin 3) (z_ord h) := by
          have heq : (lam_O h (alg.V i)) • alg.W i = B_h * A_i -
              (trace (alg.U (j_ord h).1 * A_i) * trace (alg.V (j_ord h).1 * B_h)) • alg.W (j_ord h).1 := by
            rw [hsum_pair]; abel
          rw [heq]; exact Submodule.sub_mem _ hBA_mem (Submodule.smul_mem _ _ (hWh_col h))
        have := Submodule.smul_mem _ (lam_O h (alg.V i))⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at this
      obtain ⟨q1, hq1⟩ := hWi_in_col h₁ hboth.1
      obtain ⟨q2, hq2⟩ := hWi_in_col h₂ hboth.2
      have hWi_ne := W_ne_zero_of_len21_cr7 alg hl i
      obtain ⟨k, hk⟩ : ∃ k, q1 k ≠ 0 := by
        by_contra! hall; apply hWi_ne; rw [← hq1]; ext r c; simp [vecMulVec_apply, hall c]
      apply hnp ((q1 k)⁻¹ * q2 k)
      ext r
      have hrc : z_ord h₁ r * q1 k = z_ord h₂ r * q2 k := by
        have := congrFun (congrFun (hq1.trans hq2.symm) r) k
        simpa [vecMulVec_apply] using this
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hk]
      first
        | (rw [mul_comm _ (z_ord h₂ r), hrc]; try ring)
        | (rw [mul_comm _ (z_ord h₂ r), ← hrc]; try ring)
        | (rw [hrc]; try ring)
        | (rw [← hrc]; try ring)
    -- Class linear independence on `B_s`:
    have hclass_indep : ∀ z₀ : CR7Vec K, z₀ ≠ 0 →
        LinearIndependent K (fun h : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀} =>
          (lam_O h.1).domRestrict B_s) := by
      intro z₀ hz₀
      rw [Fintype.linearIndependent_iff]; intro coef hsum h
      have hex_c (x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀}) := x.2
      choose c_of hc_ne hc_eq using hex_c
      have hsz0 : s ⬝ᵥ z₀ ≠ 0 := fun h0 => by
        have h1 := (hord_spec h.1).2.2.1
        rw [hc_eq h, dotProduct_smul, h0, smul_zero] at h1; exact h1 rfl
      -- On `B_s`, `∑ x, coef x * (s ⬝ᵥ z₀) * c_of x • x.1.1 = 0`, so `∑ x, coef x • vecMulVec x.1.1 (z_ord x.1) = 0`!
      have hsum_dir : ∑ x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀},
          (coef x * c_of x) • x.1.1 = 0 := by
        ext r
        have h1 := LinearMap.congr_fun hsum ⟨vecMulVec (Pi.single r 1) s, ⟨Pi.single r 1, rfl⟩⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.domRestrict_apply,
          LinearMap.zero_apply, smul_eq_mul] at h1
        have h2 : (∑ x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀},
            coef x * lam_O x.1 (vecMulVec (Pi.single r 1) s)) =
            (s ⬝ᵥ z₀) * (∑ x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀},
              (coef x * c_of x) * x.1.1 r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [lam_O, LinearMap.coe_mk, AddHom.coe_mk]
          rw [trace_transpose_mul_vecMulVec_cr7, vecMulVec_mulVec_cr7, hc_eq x, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, single_dotProduct, one_mul, dotProduct_comm z₀ s]; ring
        rw [h2] at h1
        have h3 := (mul_eq_zero.mp h1).resolve_left hsz0
        simpa [Finset.sum_apply] using h3
      have hsum_M : ∑ x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀},
          coef x • vecMulVec x.1.1 (z_ord x.1) = 0 := by
        have heq : (∑ x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀},
            coef x • vecMulVec x.1.1 (z_ord x.1)) =
            vecMulVec (∑ x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀},
              (coef x * c_of x) • x.1.1) z₀ := by
          ext r c; simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by rw [hc_eq x]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, hsum_dir]; ext r c; simp [vecMulVec_apply]
      -- Apply `Pd_ord h.1` to `hsum_M = 0`!
      have hPd_zero (x : {h : OrdDirs // ∃ c : K, c ≠ 0 ∧ z_ord h = c • z₀}) (hx : x ≠ h) :
          Pd_ord h.1 (vecMulVec x.1.1 (z_ord x.1)) = 0 := by
        ext r c
        have h1 := hPd_adj h.1 (vecMulVec x.1.1 (z_ord x.1)) (Matrix.single r c 1)
        have h2 : trace ((vecMulVec x.1.1 (z_ord x.1)).transpose * P2 (some h.1) (Matrix.single r c 1)) = 0 :=
          (hord_spec x.1).2.2.2 (some h.1) (fun heq => hx (Subtype.ext (Option.some.inj heq).symm))
            _ (hP2_mem (some h.1) _)
        rw [h2] at h1
        fin_cases r <;> fin_cases c <;>
          simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, Fin.sum_univ_three] using h1
      have hproj := congrArg (Pd_ord h.1) hsum_M
      rw [map_zero, map_sum, Finset.sum_eq_single h (fun x _ hx => by rw [map_smul, hPd_zero x hx, smul_zero]) (by simp),
        map_smul, hPd_self h.1 _ (hord_spec h.1).2.2.2] at hproj
      have hM_ne : vecMulVec h.1.1 (z_ord h.1) ≠ 0 := fun hz => by
        obtain ⟨j₀, _, hj₀α⟩ := Finset.mem_image.mp h.1.2
        have hα0 : h.1.1 ≠ 0 := fun h0 => (one_ne_zero : (1 : K) ≠ 0) (by
          have h1 := hα_y₀ j₀.1 j₀.2; rw [hj₀α, h0, zero_dotProduct] at h1; exact h1.symm)
        obtain ⟨k1, hk1⟩ : ∃ k1, h.1.1 k1 ≠ 0 := by simpa [funext_iff] using hα0
        obtain ⟨k2, hk2⟩ : ∃ k2, z_ord h.1 k2 ≠ 0 := by simpa [funext_iff] using (hord_spec h.1).2.1
        exact mul_ne_zero hk1 hk2 (congrFun (congrFun hz k1) k2)
      exact (smul_eq_zero.mp hproj).resolve_right hM_ne
    exact seven_plane_common_input_ten_excluded alg B_s (by rw [finrank_rowLineCR7 hs])
      N_set hN_in_Bs hBs_le_VN OrdDirs (by omega) z_ord (fun h => (hord_spec h).2.1)
      lam_O hdisj_supp hclass_indep
  · -- CASE 5B (`|G_ex| = 11`, `|O| = 3`, `r_G = 6`, `B_O = fixedColumnSpace y_star`)!
    have hO3 : O_fin.card = 3 := by omega
    have hGex11 : G_ex.card = 11 := by omega
    have hBO_dim3 : finrank K B_O = 3 := by omega
    have hBO_eq_col : B_O = fixedColumnSpace (Q := Fin 3) y_star :=
      (Submodule.eq_of_le_of_finrank_eq hcol_ystar_le_BO
        (by rw [finrank_fixedColumnSpace hy_star_ne, Fintype.card_fin, hBO_dim3])).symm
    -- Step 5B-1: Prove `N_set.ncard = 3` (kill `N_set.ncard = 4` via `cr7_cross_uv_for_V_cross`, `11 + 2 + 2 = 15 > 14`)!
    let O_I : Set I := Subtype.val '' (O_fin : Set J)
    have hOI_card3 : O_I.ncard = 3 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hO3]
    have hOI_in_cross : ∀ i ∈ O_I, alg.V i ∈ crossSubspace s y_star := by
      rintro _ ⟨j, hjO, rfl⟩
      have hlam : lam_Y j ≠ b_ex.1 := (Finset.mem_filter.mp hjO).2
      let oh : OrdDirs := ⟨α j.1, Finset.mem_image.mpr ⟨j, hjO, rfl⟩⟩
      have hm : alg.V j.1 ∈ B_O := Submodule.mem_iSup_of_mem oh
        (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [grp2, hlam, oh]⟩⟩, rfl⟩)
      obtain ⟨f, hf⟩ := hBO_eq_col ▸ hm
      change vecMulVec y_star f = alg.V j.1 at hf
      exact ⟨f, 0, by change alg.V j.1 = vecMulVec y_star f + vecMulVec 0 s; rw [← hf, show vecMulVec (0 : CR7Vec K) s = 0 from by ext r c; simp [vecMulVec], add_zero]⟩
    have hN_in_cross : ∀ i ∈ N_set, alg.V i ∈ crossSubspace s y_star := fun i hiN => by
      obtain ⟨q, hq⟩ := hN_in_Bs i hiN
      change vecMulVec q s = alg.V i at hq
      exact ⟨0, q, by change alg.V i = vecMulVec y_star 0 + vecMulVec q s; rw [← hq, show vecMulVec y_star (0 : CR7Vec K) = 0 from by ext r c; simp [vecMulVec], zero_add]⟩
    have hdisj_NO : Disjoint N_set O_I := by
      rw [Set.disjoint_left]; rintro i hiN ⟨j, _, rfl⟩; exact j.2 (hN_sub hiN)
    -- Reusable fact: `span {alg.U j.1 *ᵥ y_star | j ∈ G_ex} = F` (dim 2)!
    have hGex_a_span_F : Submodule.span K (Set.range (fun j : G_ex => alg.U j.1.1 *ᵥ y_star)) = F := by
      have hle_F : Submodule.span K (Set.range (fun j : G_ex => alg.U j.1.1 *ᵥ y_star)) ≤ F := by
        apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩
        rw [hF_eq]; change x₀ ⬝ᵥ (alg.U j.1.1 *ᵥ y_star) = 0
        rw [Matrix.dotProduct_mulVec, hU_outer j.1.1 j.1.2, smul_dotProduct, hα_ystar j.1,
          (Finset.mem_filter.mp j.2).2, sub_self, smul_zero]
      by_contra hne_F
      let M := Submodule.span K (Set.range (fun j : G_ex => alg.U j.1.1 *ᵥ y_star))
      have hlt : M < F := lt_of_le_of_ne hle_F hne_F
      obtain ⟨x_out, hx_F, hx_notM⟩ := SetLike.exists_of_lt hlt
      -- Functional `m_orth` killing `M` with `m_orth ⬝ᵥ x_out = 1`:
      let qx := M.mkQ x_out
      have hqx_ne : qx ≠ 0 := fun h0 => hx_notM ((Submodule.Quotient.mk_eq_zero M).mp h0)
      obtain ⟨Wc2, hWc2⟩ := Submodule.exists_isCompl (Submodule.span K {qx})
      let pqx := (Submodule.span K {qx}).projectionOnto Wc2 hWc2
      let m_orth : CR7Vec K := fun r => Classical.choose (Submodule.mem_span_singleton.mp (pqx (M.mkQ (Pi.single r 1))).2)
      have hm_dot (v : CR7Vec K) : m_orth ⬝ᵥ v = Classical.choose (Submodule.mem_span_singleton.mp (pqx (M.mkQ v)).2) := by
        let ψ : CR7Vec K →ₗ[K] K := {
          toFun := fun w => Classical.choose (Submodule.mem_span_singleton.mp (pqx (M.mkQ w)).2)
          map_add' := fun w1 w2 => by
            have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ w1)).2)
            have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ w2)).2)
            have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ (w1 + w2))).2)
            have heq : (pqx (M.mkQ (w1 + w2))).1 = (pqx (M.mkQ w1)).1 + (pqx (M.mkQ w2)).1 := by rw [map_add, map_add]; rfl
            exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, add_smul, h1, h2, h12, heq, sub_self])).resolve_right hqx_ne)
          map_smul' := fun r w => by
            have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ w)).2)
            have hr1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ (r • w))).2)
            have heq : (pqx (M.mkQ (r • w))).1 = r • (pqx (M.mkQ w)).1 := by rw [map_smul, map_smul]; rfl
            simp only [RingHom.id_apply, smul_eq_mul] at hr1 ⊢
            exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, mul_smul, h1, hr1, heq, sub_self])).resolve_right hqx_ne) }
        have hv : v = ∑ r : Fin 3, v r • Pi.single r (1 : K) := by ext c; simp [Finset.sum_apply, Pi.single_apply]
        change m_orth ⬝ᵥ v = ψ v
        conv_rhs => rw [hv, map_sum]
        simp only [dotProduct, map_smul, smul_eq_mul, m_orth, ψ, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hm_x : m_orth ⬝ᵥ x_out = 1 := by
        rw [hm_dot]
        have hp : pqx (M.mkQ x_out) = ⟨qx, Submodule.subset_span rfl⟩ :=
          Submodule.projectionOnto_apply_left hWc2 ⟨qx, Submodule.subset_span rfl⟩
        let c := Classical.choose (Submodule.mem_span_singleton.mp (pqx (M.mkQ x_out)).2)
        have h1 : c • qx = (pqx (M.mkQ x_out)).1 :=
          Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ x_out)).2)
        rw [hp] at h1; dsimp only at h1
        have hsub : (c - 1) • qx = 0 := by rw [sub_smul, one_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hqx_ne)
      have hm_kill (v : CR7Vec K) (hvM : v ∈ M) : m_orth ⬝ᵥ v = 0 := by
        rw [hm_dot]
        have h0 : M.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hvM
        have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqx (M.mkQ v)).2)
        rw [h0, map_zero] at h1; rw [h0, map_zero]
        exact (smul_eq_zero.mp h1).resolve_right hqx_ne
      -- Pick nonzero `f' ∈ coordinateHyperplane z_s` (`f' ≠ 0`, `f' ⬝ᵥ z_s = 0`):
      have hZ0_dim : finrank K (coordinateHyperplane z_s) = 2 := by
        have hh := finrank_coordinateHyperplane_add_one z_s hzs_ne; rw [Fintype.card_fin] at hh; omega
      have hZ0_ne1 : coordinateHyperplane z_s ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hZ0_dim; omega
      obtain ⟨f', hf'z, hf'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ0_ne1
      have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_out f') (vecMulVec y_star m_orth)
      change vecMulVec y_star m_orth * vecMulVec x_out f' =
        ∑ i : I, (trace (alg.W i * vecMulVec x_out f') * trace (alg.U i * vecMulVec y_star m_orth)) • alg.V i at hrot
      have hlhs : vecMulVec y_star m_orth * vecMulVec x_out f' = vecMulVec y_star f' := by
        rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, hm_x, one_smul]
      rw [hlhs] at hrot
      have hmem_P : vecMulVec y_star f' ∈ P := by
        rw [hrot]; refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hiG : i ∈ G
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hiG, rfl⟩)
        · by_cases hlam : lam_Y ⟨i, hiG⟩ = b_ex.1
          · have hmG : (⟨i, hiG⟩ : J) ∈ G_ex := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩
            have htr0 : trace (alg.U i * vecMulVec y_star m_orth) = 0 := by
              rw [trace_mul_vecMulVec_cr7]; exact hm_kill _ (Submodule.subset_span ⟨⟨⟨i, hiG⟩, hmG⟩, rfl⟩)
            rw [htr0, mul_zero, zero_smul]; exact Submodule.zero_mem _
          · obtain ⟨zw, hzw⟩ := hO_W_in_rowLine ⟨i, hiG⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩)
            have htr0 : trace (alg.W i * vecMulVec x_out f') = 0 := by
              rw [← hzw]; change trace (vecMulVec zw x₀ * vecMulVec x_out f') = 0
              rw [trace_mul_vecMulVec_cr7, vecMulVec_mulVec_cr7,
                show x₀ ⬝ᵥ x_out = 0 from by rw [hF_eq] at hx_F; exact hx_F, zero_smul, dotProduct_zero]
            rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _
      have h0 : vecMulVec y_star f' = 0 := (Submodule.mem_bot K).mp
        (by rw [← hP_inf_rowLine_bot f' (by rw [dotProduct_comm]; exact hf'z)]; exact ⟨hmem_P, ⟨y_star, rfl⟩⟩)
      obtain ⟨k1, hk1⟩ : ∃ k1, y_star k1 ≠ 0 := by simpa [funext_iff] using hy_star_ne
      obtain ⟨k2, hk2⟩ : ∃ k2, f' k2 ≠ 0 := by simpa [funext_iff] using hf'0
      exact mul_ne_zero hk1 hk2 (congrFun (congrFun h0 k1) k2)
    -- Also prove `P_G (vecMulVec y s)` has `finrank range = 2` (since `ker = span {y_star}`):
    let φ_s : CR7Vec K →ₗ[K] CR7Mat K := {
      toFun := fun y => P2 none (vecMulVec y s)
      map_add' := fun y1 y2 => by rw [add_vecMulVec, map_add]
      map_smul' := fun r y => by rw [smul_vecMulVec_cr7, map_smul, RingHom.id_apply] }
    have hφs_formula (y : CR7Vec K) :
        φ_s y = ∑ j : G_ex, (trace (alg.W j.1.1 * vecMulVec x_star s) * (γ j.1.1 * (α j.1.1 ⬝ᵥ y))) • alg.V j.1.1 := by
      have hrot := alg.rotate.rotate.exact_formula (vecMulVec x_star s) (vecMulVec y x₀)
      change vecMulVec y x₀ * vecMulVec x_star s =
        ∑ i : I, (trace (alg.W i * vecMulVec x_star s) * trace (alg.U i * vecMulVec y x₀)) • alg.V i at hrot
      have hlhs : vecMulVec y x₀ * vecMulVec x_star s = vecMulVec y s := by
        rw [vecMulVec_mul_cr7, vecMul_vecMulVec_cr7, dotProduct_comm, hx_star, one_smul]
      rw [hlhs] at hrot
      have h1 := congrArg (P2 none) hrot; rw [map_sum] at h1; change P2 none (vecMulVec y s) = _; rw [h1]
      have hsumJ : (∑ i : I, P2 none ((trace (alg.W i * vecMulVec x_star s) *
          trace (alg.U i * vecMulVec y x₀)) • alg.V i)) =
          ∑ j : J, P2 none ((trace (alg.W j.1 * vecMulVec x_star s) *
            trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) := by
        apply Finset.sum_congr_set J _ _ (fun _ _ => rfl)
        intro i hiJ
        have hxU : x₀ ᵥ* alg.U i = 0 := (hCold_iff (alg.U i)).mpr (not_not.mp hiJ)
        have htrU : trace (alg.U i * vecMulVec y x₀) = 0 := by
          rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hxU, zero_dotProduct]
        rw [htrU, mul_zero, zero_smul, map_zero]
      rw [hsumJ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : J => lam_Y j = b_ex.1)]
      have hnot : ∑ j ∈ Finset.univ.filter (fun j : J => ¬ lam_Y j = b_ex.1),
          P2 none ((trace (alg.W j.1 * vecMulVec x_star s) *
            trace (alg.U j.1 * vecMulVec y x₀)) • alg.V j.1) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hne' : grp2 j ≠ none := by simp [grp2, (Finset.mem_filter.mp hj).2]
          have hmem : alg.V j.1 ∈ B2 (grp2 j) :=
            Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩, rfl⟩
          rw [map_smul, hP2_orth none (grp2 j) hne'.symm _ hmem, smul_zero]
      rw [hnot, add_zero, ← Finset.sum_attach G_ex]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmem : alg.V j.1.1 ∈ B2 none := Submodule.subset_span ⟨⟨j.1, by rw [hGex_eq]; exact j.2⟩, rfl⟩
      have htrU : trace (alg.U j.1.1 * vecMulVec y x₀) = γ j.1.1 * (α j.1.1 ⬝ᵥ y) := by
        rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hU_outer j.1.1 j.1.2,
          smul_dotProduct, smul_eq_mul, dotProduct_comm]
      rw [map_smul, hP2_self none _ hmem, htrU]
    have hφs_rng2 : finrank K φ_s.range = 2 := by
      have hker : φ_s.ker = Submodule.span K {y_star} := by
        ext y; constructor
        · intro hy
          have hBO : vecMulVec y s ∈ B_O := by
            rw [← hP2_sum (vecMulVec y s), Fintype.sum_option, show P2 none (vecMulVec y s) = 0 from hy, zero_add]
            exact Submodule.sum_mem _ fun h _ => Submodule.mem_iSup_of_mem h (hP2_mem (some h) _)
          obtain ⟨f, hf⟩ := hBO_eq_col ▸ hBO
          obtain ⟨k, hk⟩ : ∃ k, s k ≠ 0 := by simpa [funext_iff] using hs
          refine Submodule.mem_span_singleton.mpr ⟨f k * (s k)⁻¹, ?_⟩
          ext r
          have hrc : y_star r * f k = y r * s k := by simpa [vecMulVec_apply] using congrFun (congrFun hf r) k
          simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hk]
          first
            | (rw [mul_comm (f k) (y_star r), hrc]; try ring)
            | (rw [mul_comm (f k) (y r), ← hrc]; try ring)
            | (rw [← hrc]; try ring)
            | (rw [hrc]; try ring)
        · intro hy; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          change P2 none (vecMulVec (c • y_star) s) = 0
          rw [smul_vecMulVec_cr7, map_smul]
          have hBO : vecMulVec y_star s ∈ B_O := hBO_eq_col.symm ▸ ⟨s, rfl⟩
          have hle : B_O ≤ (P2 none).ker := iSup_le fun h b hb => hP2_orth none (some h) (by simp) b hb
          rw [show P2 none (vecMulVec y_star s) = 0 from hle hBO, smul_zero]
      have hrn := φ_s.finrank_range_add_finrank_ker
      rw [hker, finrank_span_singleton hy_star_ne, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn; omega
    -- Kill `N_set.ncard = 4` → hence `N_set.ncard = 3`!
    have hN3 : N_set.ncard = 3 := by
      rcases hN_card_range with h3 | h4
      · exact h3
      · exfalso
        have hNO_sub : N_set ∪ O_I ⊆ {i : I | alg.V i ∈ crossSubspace s y_star} :=
          Set.union_subset hN_in_cross hOI_in_cross
        have hNO7 : (N_set ∪ O_I).ncard = 7 := by
          rw [Set.ncard_union_eq hdisj_NO (Set.toFinite N_set) (Set.toFinite O_I), h4, hOI_card3]
        have hcross_eq : {i : I | alg.V i ∈ crossSubspace s y_star} = N_set ∪ O_I :=
          (Set.eq_of_subset_of_ncard_le hNO_sub
            (by rw [hNO7]; exact alg.rotate.rotate.cross_subspace_capacity_le_seven hl s y_star hs hy_star_ne)
            (Set.toFinite _)).symm
        let J_c : Set I := {i : I | alg.V i ∈ crossSubspace s y_star}ᶜ
        have hGex_in_Jc (j : G_ex) : j.1.1 ∈ J_c := by
          change j.1.1 ∉ {i : I | alg.V i ∈ crossSubspace s y_star}
          rw [hcross_eq]; rintro (hN | ⟨j', hj'O, hj'eq⟩)
          · exact j.1.2 (hN_sub hN)
          · have h1 : j.1 = j' := Subtype.ext hj'eq.symm
            exact (Finset.mem_filter.mp hj'O).2 (h1 ▸ (Finset.mem_filter.mp j.2).2)
        have hL_in_Jc (i : I) (hiL : i ∈ L_set) : i ∈ J_c := by
          change i ∉ {i : I | alg.V i ∈ crossSubspace s y_star}
          rw [hcross_eq]; rintro (hN | ⟨j', _, rfl⟩)
          · exact hN.2 hiL
          · exact j'.2 hiL.1
        have hU_ge2 : 2 ≤ finrank K (Submodule.span K (Set.range (fun j : J_c => alg.U j.1 *ᵥ y_star))) := by
          have hle : F ≤ Submodule.span K (Set.range (fun j : J_c => alg.U j.1 *ᵥ y_star)) := by
            rw [← hGex_a_span_F]; apply Submodule.span_le.mpr
            rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨⟨j.1.1, hGex_in_Jc j⟩, rfl⟩
          have hm := Submodule.finrank_mono hle; rwa [hF] at hm
        -- `span {s ᵥ* alg.W j | j ∈ J_c}` has dim `≥ 2` (one nonzero in `span {x₀}` from `G_ex`, one outside `span {x₀}` from `L_set`)!
        have hW_ge2 : 2 ≤ finrank K (Submodule.span K (Set.range (fun j : J_c => s ᵥ* alg.W j.1))) := by
          obtain ⟨j_g, hjg_tr⟩ : ∃ j : G_ex, trace (alg.W j.1.1 * vecMulVec x_star s) ≠ 0 := by
            by_contra! hall
            have h0 : φ_s.range = ⊥ := by
              rw [LinearMap.range_eq_bot]; apply LinearMap.ext; intro y
              simp only [LinearMap.zero_apply, hφs_formula y]
              exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul, zero_smul]
            rw [h0, finrank_bot] at hφs_rng2; omega
          have hw1_ne : s ᵥ* alg.W j_g.1.1 ≠ 0 := fun hz => hjg_tr (by
            rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, hz, zero_dotProduct])
          have hw1_in_x0 : s ᵥ* alg.W j_g.1.1 ∈ Submodule.span K {x₀} := by
            have hkill (v : CR7Vec K) (hv : v ∈ F) : (s ᵥ* alg.W j_g.1.1) ⬝ᵥ v = 0 := by
              rw [← Matrix.dotProduct_mulVec, ← trace_mul_vecMulVec_cr7]
              exact (Coefficients.mem_supportedTests _ _ _).mp (hT_cr v hv) j_g.1.1 j_g.1.2
            have horth_eq : coordinateOrthogonal F = Submodule.span K {x₀} :=
              eq_span_singleton_of_mem_of_finrank_eq_one horth hx₀_mem hx₀_ne
            rw [← horth_eq]; intro v hv; change v ⬝ᵥ (s ᵥ* alg.W j_g.1.1) = 0
            rw [dotProduct_comm]; exact hkill v hv
          obtain ⟨i_L, hiL⟩ : ∃ i : I, i ∈ L_set := by
            have hnd := ncard_diff_of_subset_cr7 hL_sub
            have hne0 : L_set.ncard ≠ 0 := by rw [hG7] at hnd; change N_set.ncard + L_set.ncard = 7 at hnd; omega
            by_contra! hall; have hem : L_set = ∅ := Set.eq_empty_iff_forall_notMem.mpr hall
            rw [hem, Set.ncard_empty] at hne0; exact hne0 rfl
          obtain ⟨v_L, hvLF, hvL_tr⟩ : ∃ v ∈ F, alg.toCoefficients.gamma (vecMulVec v s) i_L ≠ 0 := by
            have hiIpos : i_L ∈ I_pos := by rw [hIpos_eq_G]; exact hiL.1
            exact hiIpos.2
          have hw2_not_x0 : s ᵥ* alg.W i_L ∉ Submodule.span K {x₀} := fun hm => by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
            apply hvL_tr
            change trace (alg.W i_L * vecMulVec v_L s) = 0
            rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, ← hc, smul_dotProduct,
              show x₀ ⬝ᵥ v_L = 0 from by rw [hF_eq] at hvLF; exact hvLF, smul_zero]
          have hli : LinearIndependent K ![s ᵥ* alg.W j_g.1.1, s ᵥ* alg.W i_L] := by
            rw [LinearIndependent.pair_iff]; intro a b hab
            by_cases hb : b = 0
            · rw [hb, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hw1_ne, hb⟩
            · exfalso; apply hw2_not_x0
              have h1 : s ᵥ* alg.W i_L = (-(b⁻¹ * a)) • (s ᵥ* alg.W j_g.1.1) := by
                have h2 : b • (s ᵥ* alg.W i_L) = (-a) • (s ᵥ* alg.W j_g.1.1) := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
                calc s ᵥ* alg.W i_L = b⁻¹ • (b • (s ᵥ* alg.W i_L)) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
                  _ = b⁻¹ • ((-a) • (s ᵥ* alg.W j_g.1.1)) := by rw [h2]
                  _ = (-(b⁻¹ * a)) • (s ᵥ* alg.W j_g.1.1) := by rw [smul_smul]; ring_nf
              rw [h1]; exact Submodule.smul_mem _ _ hw1_in_x0
          have hle : Submodule.span K (Set.range ![s ᵥ* alg.W j_g.1.1, s ᵥ* alg.W i_L]) ≤
              Submodule.span K (Set.range (fun j : J_c => s ᵥ* alg.W j.1)) := by
            apply Submodule.span_le.mpr; rintro _ ⟨k, rfl⟩
            fin_cases k
            · exact Submodule.subset_span ⟨⟨j_g.1.1, hGex_in_Jc j_g⟩, rfl⟩
            · exact Submodule.subset_span ⟨⟨i_L, hL_in_Jc i_L hiL⟩, rfl⟩
          have hm := Submodule.finrank_mono hle
          rwa [finrank_span_eq_card hli, Fintype.card_fin] at hm
        have huv := cr7_cross_uv_for_V_cross alg hl s y_star hs hy_star_ne
        dsimp only at huv
        have hc7 : ({i : I | alg.V i ∈ crossSubspace s y_star} : Set I).ncard = 7 := by rw [hcross_eq, hNO7]
        dsimp only [J_c] at hU_ge2 hW_ge2
        rw [hc7] at huv; omega
    -- Step 5B-2: Joint substitution on `G_ex` (`|G_ex| = 11`) + quotient rank `≥ 9` → `9 + u + v + q ≤ 11`!
    let Q_zero : Finset G_ex := Finset.univ.filter (fun j : G_ex => alg.V j.1.1 ∈ P ⊔ B_O)
    let G_rem : Finset G_ex := Finset.univ.filter (fun j : G_ex => alg.V j.1.1 ∉ P ⊔ B_O)
    let q_val : ℕ := Q_zero.card
    let a_ext : G_rem → CR7Vec K := fun j => alg.U j.1.1.1 *ᵥ y_star
    let c_ext : G_rem → CR7Vec K := fun j => s ᵥ* alg.W j.1.1.1
    let u_val : ℕ := finrank K (Submodule.span K (Set.range a_ext))
    let v_val : ℕ := finrank K (Submodule.span K (Set.range c_ext))
    have hq_rem : q_val + G_rem.card = 11 := by
      have h := card_filter_add_card_filter_not_cr7 (fun j : G_ex => alg.V j.1.1 ∈ P ⊔ B_O)
      rw [Fintype.card_coe, hGex11] at h; exact h
    -- Prove `9 + u_val + v_val + q_val ≤ 11`!
    have hjoint : 9 + u_val + v_val + q_val ≤ 11 := by
      -- Pick `S_u ⊆ G_rem` (`S_u.card = u_val`) basis of `a_ext`, with dual `p_u`!
      obtain ⟨S_u, hSu_card, hSu_li⟩ := pick_span_basis_subset_w64 a_ext u_val le_rfl
      obtain ⟨p_u, hp_u⟩ := dual_basis_for_subset_w64 a_ext S_u hSu_li
      -- Annihilator `(P ⊔ B_O)^⊥` (`trace(M * B_test) = 0` for all `M ∈ P ⊔ B_O`) has `B_test *ᵥ y_star = 0` and `s ᵥ* B_test = 0`!
      let PB_orth : Submodule K (CR7Mat K) := {
        carrier := {B | ∀ M ∈ P ⊔ B_O, trace (M * B) = 0}
        zero_mem' := fun _ _ => by simp
        add_mem' := fun h1 h2 M hM => by rw [Matrix.mul_add, trace_add, h1 M hM, h2 M hM, add_zero]
        smul_mem' := fun c _ h1 M hM => by rw [Matrix.mul_smul, trace_smul, h1 M hM, smul_zero] }
      have hPB_kill_ystar (B : CR7Mat K) (hB : B ∈ PB_orth) : B *ᵥ y_star = 0 := by
        ext r
        have hm : vecMulVec y_star (Pi.single r 1) ∈ P ⊔ B_O := Submodule.mem_sup_right (hBO_eq_col.symm ▸ ⟨Pi.single r 1, rfl⟩)
        have h0 := hB _ hm
        rw [Matrix.trace_mul_comm, trace_mul_vecMulVec_cr7, single_dotProduct, one_mul] at h0; exact h0
      have hPB_kill_s (B : CR7Mat K) (hB : B ∈ PB_orth) : s ᵥ* B = 0 := by
        ext c
        have hm : vecMulVec (Pi.single c 1) s ∈ P ⊔ B_O := Submodule.mem_sup_left (hBs_le_P ⟨Pi.single c 1, rfl⟩)
        have h0 := hB _ hm
        rw [Matrix.trace_mul_comm, trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h0; exact h0
      have hPB_trace (A B C : CR7Mat K) (hB : B ∈ PB_orth) :
          trace (C * B * A) = ∑ j : G_rem, trace (alg.U j.1.1.1 * A) * trace (alg.V j.1.1.1 * B) * trace (alg.W j.1.1.1 * C) := by
        rw [alg.trace_identity A B C]
        have honly (i : I) (hnot : ¬ ∃ j : G_rem, j.1.1.1 = i) :
            trace (alg.U i * A) * trace (alg.V i * B) * trace (alg.W i * C) = 0 := by
          have hV_mem : alg.V i ∈ P ⊔ B_O := by
            by_cases hiG : i ∈ G
            · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hiG, rfl⟩)
            · by_cases hlam : lam_Y ⟨i, hiG⟩ = b_ex.1
              · by_contra hnotPB
                have hjG : (⟨i, hiG⟩ : J) ∈ G_ex := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩
                have hjR : (⟨⟨i, hiG⟩, hjG⟩ : G_ex) ∈ G_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotPB⟩
                exact hnot ⟨⟨⟨⟨i, hiG⟩, hjG⟩, hjR⟩, rfl⟩
              · let oh : OrdDirs := ⟨α i, Finset.mem_image.mpr ⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam⟩, rfl⟩⟩
                exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem oh
                  (Submodule.subset_span ⟨⟨⟨i, hiG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [grp2, hlam, oh]⟩⟩, rfl⟩))
          rw [hB (alg.V i) hV_mem, mul_zero, zero_mul]
        symm
        calc ∑ j : G_rem, trace (alg.U j.1.1.1 * A) * trace (alg.V j.1.1.1 * B) * trace (alg.W j.1.1.1 * C)
            = ∑ i ∈ Finset.univ.image (fun j : G_rem => j.1.1.1),
                trace (alg.U i * A) * trace (alg.V i * B) * trace (alg.W i * C) := by
              rw [Finset.sum_image (fun j1 _ j2 _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))]
          _ = ∑ i : I, trace (alg.U i * A) * trace (alg.V i * B) * trace (alg.W i * C) := by
              apply Finset.sum_subset (Finset.subset_univ _)
              intro i _ hi_not; apply honly i; rintro ⟨j, rfl⟩; exact hi_not (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      -- Every `k ∈ S_u` has `c_ext k ∈ span {c_ext j | j ∈ G_rem \ S_u}` (same trick as `WP1A_CrossBudgets`!)
      have hc_rest : Submodule.span K (Set.range c_ext) =
          Submodule.span K (Set.range (fun j : {j : G_rem // j ∉ S_u} => c_ext j.1)) := by
        apply le_antisymm _ (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩))
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        by_cases hk : k ∈ S_u
        · -- Pick `B_k ∈ PB_orth` with `trace (alg.V k * B_k) ≠ 0` (since `alg.V k ∉ P ⊔ B_O`)!
          have hk_not : alg.V k.1.1.1 ∉ P ⊔ B_O := (Finset.mem_filter.mp k.2).2
          let qV := (P ⊔ B_O).mkQ (alg.V k.1.1.1)
          have hqV_ne : qV ≠ 0 := fun h0 => hk_not ((Submodule.Quotient.mk_eq_zero _).mp h0)
          obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl (Submodule.span K {qV})
          let pqV := (Submodule.span K {qV}).projectionOnto Wc hWc
          let ψV : CR7Mat K →ₗ[K] K := {
            toFun := fun M => Classical.choose (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ M)).2)
            map_add' := fun M1 M2 => by
              have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ M1)).2)
              have h2 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ M2)).2)
              have h12 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ (M1 + M2))).2)
              have heq : (pqV ((P ⊔ B_O).mkQ (M1 + M2))).1 = (pqV ((P ⊔ B_O).mkQ M1)).1 + (pqV ((P ⊔ B_O).mkQ M2)).1 := by rw [map_add, map_add]; rfl
              exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, add_smul, h1, h2, h12, heq, sub_self])).resolve_right hqV_ne)
            map_smul' := fun r M => by
              have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ M)).2)
              have hr1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ (r • M))).2)
              have heq : (pqV ((P ⊔ B_O).mkQ (r • M))).1 = r • (pqV ((P ⊔ B_O).mkQ M)).1 := by rw [map_smul, map_smul]; rfl
              simp only [RingHom.id_apply, smul_eq_mul] at hr1 ⊢
              exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, mul_smul, h1, hr1, heq, sub_self])).resolve_right hqV_ne) }
          let B_k : CR7Mat K := Matrix.of fun c r => ψV (Matrix.single r c 1)
          have htrBk (M : CR7Mat K) : trace (M * B_k) = ψV M := by
            have hM : M = ∑ r : Fin 3, ∑ c : Fin 3, M r c • Matrix.single r c (1 : K) := by
              ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]
            conv_rhs => rw [hM, map_sum]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, B_k, Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
          have hBk_PB : B_k ∈ PB_orth := fun M hM => by
            rw [htrBk]; dsimp only [ψV, LinearMap.coe_mk, AddHom.coe_mk]
            have h0 : (P ⊔ B_O).mkQ M = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hM
            have h1 := Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ M)).2)
            rw [h0, map_zero] at h1; rw [h0, map_zero]
            exact (smul_eq_zero.mp h1).resolve_right hqV_ne
          have hBk_k : trace (alg.V k.1.1.1 * B_k) = 1 := by
            rw [htrBk]; dsimp only [ψV, LinearMap.coe_mk, AddHom.coe_mk]
            have hp : pqV ((P ⊔ B_O).mkQ (alg.V k.1.1.1)) = ⟨qV, Submodule.subset_span rfl⟩ :=
              Submodule.projectionOnto_apply_left hWc ⟨qV, Submodule.subset_span rfl⟩
            let c := Classical.choose (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ (alg.V k.1.1.1))).2)
            have h1 : c • qV = (pqV ((P ⊔ B_O).mkQ (alg.V k.1.1.1))).1 :=
              Classical.choose_spec (Submodule.mem_span_singleton.mp (pqV ((P ⊔ B_O).mkQ (alg.V k.1.1.1))).2)
            rw [hp] at h1; dsimp only at h1
            have hsub : (c - 1) • qV = 0 := by rw [sub_smul, one_smul, h1, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hqV_ne)
          -- Plug `A = vecMulVec y_star (p_u ⟨k, hk⟩)`, `B = B_k`, `C = vecMulVec (Pi.single r 1) s`:
          have hck_eq : c_ext k = -∑ j : {j : G_rem // j ∉ S_u},
              ((a_ext j.1 ⬝ᵥ p_u ⟨k, hk⟩) * trace (alg.V j.1.1.1.1 * B_k)) • c_ext j.1 := by
            ext r
            have htr0 := hPB_trace (vecMulVec y_star (p_u ⟨k, hk⟩)) B_k (vecMulVec (Pi.single r 1) s) hBk_PB
            have hlhs0 : vecMulVec (Pi.single r 1) s * B_k * vecMulVec y_star (p_u ⟨k, hk⟩) = 0 := by
              rw [vecMulVec_mul_cr7, hPB_kill_s B_k hBk_PB]
              have : vecMulVec (Pi.single r (1 : K)) (0 : CR7Vec K) = 0 := by ext a b; simp [vecMulVec_apply]
              rw [this, Matrix.zero_mul]
            rw [hlhs0, trace_zero] at htr0
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : G_rem => j ∈ S_u)] at htr0
            have hSu_term : ∑ j ∈ Finset.univ.filter (fun j : G_rem => j ∈ S_u),
                trace (alg.U j.1.1.1 * vecMulVec y_star (p_u ⟨k, hk⟩)) * trace (alg.V j.1.1.1 * B_k) *
                  trace (alg.W j.1.1.1 * vecMulVec (Pi.single r 1) s) = c_ext k r := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [Finset.sum_eq_single k]
              · rw [trace_mul_vecMulVec_cr7, dotProduct_comm, show alg.U k.1.1.1 *ᵥ y_star = a_ext k from rfl,
                  hp_u ⟨k, hk⟩ ⟨k, hk⟩, if_pos rfl, one_mul, hBk_k, one_mul,
                  trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]; try rfl
              · intro j hj hjk
                rw [trace_mul_vecMulVec_cr7, dotProduct_comm, show alg.U j.1.1.1 *ᵥ y_star = a_ext j from rfl,
                  hp_u ⟨j, hj⟩ ⟨k, hk⟩, if_neg (fun h => hjk (congrArg Subtype.val h)), zero_mul, zero_mul]
              · intro hm; exact False.elim (hm hk)
            rw [hSu_term] at htr0
            have hrest_eq : ∑ j ∈ Finset.univ.filter (fun j : G_rem => j ∉ S_u),
                trace (alg.U j.1.1.1 * vecMulVec y_star (p_u ⟨k, hk⟩)) * trace (alg.V j.1.1.1 * B_k) *
                  trace (alg.W j.1.1.1 * vecMulVec (Pi.single r 1) s) =
                ∑ j : {j : G_rem // j ∉ S_u},
                  ((a_ext j.1 ⬝ᵥ p_u ⟨k, hk⟩) * trace (alg.V j.1.1.1.1 * B_k)) * c_ext j.1 r := by
              rw [Finset.sum_subtype (Finset.univ.filter (fun j : G_rem => j ∉ S_u))
                (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
                (fun j => trace (alg.U j.1.1.1 * vecMulVec y_star (p_u ⟨k, hk⟩)) * trace (alg.V j.1.1.1 * B_k) *
                  trace (alg.W j.1.1.1 * vecMulVec (Pi.single r 1) s))]
              refine Finset.sum_congr rfl fun j _ => by
                rw [trace_mul_vecMulVec_cr7, dotProduct_comm (p_u ⟨k, hk⟩), trace_mul_vecMulVec_cr7,
                  Matrix.dotProduct_mulVec, dotProduct_single, mul_one]; try rfl
            rw [hrest_eq] at htr0
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using eq_neg_of_add_eq_zero_left htr0.symm
          rw [hck_eq]; exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      -- Pick `S_v ⊆ G_rem \ S_u` (`S_v.card = v_val`, DISJOINT from `S_u`) basis of `c_ext`, with dual `w_v`!
      have hv_dim : v_val ≤ finrank K (Submodule.span K (Set.range (fun j : {j : G_rem // j ∉ S_u} => c_ext j.1))) := by
        rw [← hc_rest]
      obtain ⟨S_v_sub, hSv_card, hSv_li⟩ := pick_span_basis_subset_w64
        (fun j : {j : G_rem // j ∉ S_u} => c_ext j.1) v_val hv_dim
      obtain ⟨w_v, hw_v⟩ := dual_basis_for_subset_w64
        (fun j : {j : G_rem // j ∉ S_u} => c_ext j.1) S_v_sub hSv_li
      let S_v : Finset G_rem := S_v_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSv_card' : S_v.card = v_val := by rw [Finset.card_map, hSv_card]
      have hSuv_disj : Disjoint S_u S_v := by
        rw [Finset.disjoint_left]; intro j hjU hjV
        obtain ⟨⟨j', hj'⟩, _, rfl⟩ := Finset.mem_map.mp hjV; exact hj' hjU
      let S_final : Finset G_rem := Finset.univ \ (S_u ∪ S_v)
      have hSfinal_card : S_final.card + u_val + v_val = G_rem.card := by
        have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (S_u ∪ S_v))
        have h2 := Finset.card_union_of_disjoint hSuv_disj
        have hle : (S_u ∪ S_v).card ≤ G_rem.card := by
          simpa [Finset.card_univ, Fintype.card_coe] using Finset.card_le_card (Finset.subset_univ (S_u ∪ S_v))
        rw [Finset.card_univ, Fintype.card_coe] at h1
        change S_final.card = G_rem.card - (S_u ∪ S_v).card at h1
        omega
      -- Now evaluate the exact 3-slice quotient tensor on `S_final` using `cr7_quotient_rank_nine_of_H_bar`!
      -- Choose bases `(y_star, y_a, y_b)` of `K³` (via `Q_B` with col 0 = `y_star`) and `(s, f_a, f_b)` of `K³` (via `R_B` with row 0 = `s`, col 0 of `R_B⁻¹` = `z_s`)!
      obtain ⟨Q_B, hQB0⟩ := exists_unit_col0_cr7 y_star hy_star_ne
      -- Actually build `R_B` directly with row 0 = `s` AND `(R_B⁻¹)` col 0 = `z_s`:
      have hZ0_dim : finrank K (coordinateHyperplane z_s) = 2 := by
        have hh := finrank_coordinateHyperplane_add_one z_s hzs_ne; rw [Fintype.card_fin] at hh; omega
      have hZ0_ne2 : coordinateHyperplane z_s ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hZ0_dim; omega
      obtain ⟨f_a, hfa_z, hfa_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ0_ne2
      obtain ⟨f_b, hfb_z, hfb_not⟩ : ∃ f_b ∈ coordinateHyperplane z_s, f_b ∉ Submodule.span K {f_a} := by
        by_contra! hall
        have hm := Submodule.finrank_mono (fun v hv => hall v hv : coordinateHyperplane z_s ≤ Submodule.span K {f_a})
        rw [hZ0_dim, finrank_span_singleton hfa_ne] at hm; omega
      have hli_sfa : LinearIndependent K ![s, f_a, f_b] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc0 : c 0 = 0 := by
          have hd : (∑ k : Fin 3, c k • ![s, f_a, f_b] k) ⬝ᵥ z_s = 0 := by rw [hc, zero_dotProduct]
          rw [Fin.sum_univ_three, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct] at hd
          change c 0 • (s ⬝ᵥ z_s) + c 1 • (f_a ⬝ᵥ z_s) + c 2 • (f_b ⬝ᵥ z_s) = 0 at hd
          rw [dotProduct_comm s z_s, hsz, show f_a ⬝ᵥ z_s = 0 from by rw [dotProduct_comm]; exact hfa_z,
            show f_b ⬝ᵥ z_s = 0 from by rw [dotProduct_comm]; exact hfb_z,
            smul_eq_mul, mul_one, smul_zero, smul_zero, add_zero, add_zero] at hd
          exact hd
        have h12 : c 1 • f_a + c 2 • f_b = 0 := by
          rw [Fin.sum_univ_three] at hc
          change c 0 • s + c 1 • f_a + c 2 • f_b = 0 at hc
          rwa [hc0, zero_smul, zero_add] at hc
        have hc2 : c 2 = 0 := by
          by_contra h2; apply hfb_not
          have h1 : c 2 • f_b = (-c 1) • f_a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h12
          refine Submodule.mem_span_singleton.mpr ⟨-(c 2)⁻¹ * c 1, ?_⟩
          calc (-(c 2)⁻¹ * c 1) • f_a = (c 2)⁻¹ • ((-c 1) • f_a) := by rw [smul_smul]; ring_nf
            _ = (c 2)⁻¹ • (c 2 • f_b) := by rw [h1]
            _ = f_b := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
        rw [hc2, zero_smul, add_zero] at h12
        have hc1 : c 1 = 0 := (smul_eq_zero.mp h12).resolve_right hfa_ne
        intro k; fin_cases k <;> [exact hc0; exact hc1; exact hc2]
      let R_mat : CR7Mat K := Matrix.of fun r c => ![s, f_a, f_b] r c
      have hR_det : R_mat.det ≠ 0 := by
        have hinj : Function.Injective R_mat.vecMulLinear := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
          have hv' : ∑ r : Fin 3, v r • ![s, f_a, f_b] r = 0 := by
            ext c; simpa [R_mat, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun (LinearMap.mem_ker.mp hv) c
          ext r; exact Fintype.linearIndependent_iff.mp hli_sfa v hv' r
        let eR := LinearEquiv.ofBijective R_mat.vecMulLinear
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
        let L : CR7Mat K := Matrix.of fun r c => eR.symm (Pi.single r 1) c
        have hLR : L * R_mat = 1 := by
          ext r c
          have h1 := congrFun (eR.apply_symm_apply (Pi.single r (1 : K))) c
          change (R_mat.vecMulLinear (eR.symm (Pi.single r (1 : K)))) c = (Pi.single r (1 : K) : CR7Vec K) c at h1
          simpa [L, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
            Matrix.one_apply, Pi.single_apply, eq_comm] using h1.symm
        intro hd0; have h1 := congrArg Matrix.det hLR; rw [Matrix.det_mul, Matrix.det_one, hd0, mul_zero] at h1; exact (one_ne_zero : (1 : K) ≠ 0) h1.symm
      let R_B : (CR7Mat K)ˣ := ((Matrix.isUnit_iff_isUnit_det R_mat).mpr (isUnit_iff_ne_zero.mpr hR_det)).unit
      -- Embed `2×2` matrices into `B`-test space via `Q_B.val * emb22(M) * R_B.val` (row 0 = 0, col 0 = 0)!
      -- Check: `Q_B.inv * H * R_B.inv` restricted to `Fin 2 × Fin 2` (`r+1, c+1`) is `H_bar`!
      let H_conj : CR7Mat K := Q_B.inv * H * R_B.inv
      let H_bar : Matrix (Fin 2) (Fin 2) K := Matrix.of fun r c => H_conj r.succ c.succ
      have hH_bar_ne : H_bar ≠ 0 := by
        intro h0
        -- If `H_bar = 0`, then `H_conj` has `(r ≠ 0 ∧ c ≠ 0) → H_conj r c = 0`, AND `H_conj *ᵥ e₀ = Q_B.inv * (H *ᵥ z_s) = 0`!
        -- Wait: `R_B.val *ᵥ z_s = ![1, 0, 0]`, so `R_B.inv *ᵥ ![1, 0, 0] = z_s`, so col 0 of `H_conj` is `0`!
        -- Hence `H_conj` ONLY has row 0 nonzero, so `H_conj.rank ≤ 1`, so `H.rank ≤ 1`, contradicting `H.rank ≥ 2`!
        have hRzs : R_B.inv *ᵥ Pi.single 0 (1 : K) = z_s := by
          have h1 : R_B.val *ᵥ z_s = Pi.single 0 (1 : K) := by
            ext r; fin_cases r <;> simp [R_B, R_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            · simpa [dotProduct, Fin.sum_univ_three] using (dotProduct_comm s z_s).trans hsz
            · simpa [dotProduct, Fin.sum_univ_three] using (dotProduct_comm f_a z_s).trans hfa_z
            · simpa [dotProduct, Fin.sum_univ_three] using (dotProduct_comm f_b z_s).trans hfb_z
          rw [← h1, Matrix.mulVec_mulVec, R_B.inv_val, Matrix.one_mulVec]
        have hcol0 : ∀ r : Fin 3, H_conj r 0 = 0 := fun r => by
          have h1 : H_conj *ᵥ Pi.single 0 (1 : K) = 0 := by
            simp only [H_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hRzs, show H *ᵥ z_s = 0 from hH_B0, Matrix.mulVec_zero]
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h1 r
        have hrow_only : H_conj = vecMulVec (Pi.single 0 1) (H_conj 0) := by
          ext r c; fin_cases r
          · simp [vecMulVec_apply, Pi.single_apply]
          · fin_cases c
            · simp [vecMulVec_apply, Pi.single_apply, hcol0 1]
            · have := congrFun (congrFun h0 0) 0; simpa [H_bar, vecMulVec_apply, Pi.single_apply] using this
            · have := congrFun (congrFun h0 0) 1; simpa [H_bar, vecMulVec_apply, Pi.single_apply] using this
          · fin_cases c
            · simp [vecMulVec_apply, Pi.single_apply, hcol0 2]
            · have := congrFun (congrFun h0 1) 0; simpa [H_bar, vecMulVec_apply, Pi.single_apply] using this
            · have := congrFun (congrFun h0 1) 1; simpa [H_bar, vecMulVec_apply, Pi.single_apply] using this
        have hH_eq : H = vecMulVec (Q_B.val *ᵥ Pi.single 0 1) (H_conj 0 ᵥ* R_B.val) := by
          have h1 : H = Q_B.val * H_conj * R_B.val := by
            simp only [H_conj, Matrix.mul_assoc, R_B.inv_val, Matrix.mul_one]
            rw [← Matrix.mul_assoc Q_B.val, Q_B.val_inv, Matrix.one_mul]
          conv_lhs => rw [h1, hrow_only, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
        have hH1 : H.rank ≤ 1 := by rw [hH_eq]; exact rank_vecMulVec_le_one_cr7 _ _
        omega
      -- Choose a 3-element basis `M_sl : Fin 3 → Matrix (Fin 2) (Fin 2) K` of `{M | trace (H_barᵀ * M) = 0}`!
      let orthH : Submodule K (Matrix (Fin 2) (Fin 2) K) := {
        carrier := {M | trace (H_bar.transpose * M) = 0}
        zero_mem' := by simp
        add_mem' := fun h1 h2 => by change trace (H_bar.transpose * (_ + _)) = 0; rw [Matrix.mul_add, trace_add, h1, h2, add_zero]
        smul_mem' := fun c _ h1 => by change trace (H_bar.transpose * (_ • _)) = 0; rw [Matrix.mul_smul, trace_smul, h1, smul_zero] }
      have hdim_orthH : finrank K orthH = 3 := by
        let φH : Matrix (Fin 2) (Fin 2) K →ₗ[K] K := {
          toFun := fun M => trace (H_bar.transpose * M)
          map_add' := fun M1 M2 => by rw [Matrix.mul_add, trace_add]
          map_smul' := fun c M => by rw [Matrix.mul_smul, trace_smul, RingHom.id_apply, smul_eq_mul] }
        have hφ_ne : φH ≠ 0 := fun hz => hH_bar_ne (by
          ext r c
          have h1 := LinearMap.congr_fun hz (Matrix.single r c 1)
          fin_cases r <;> fin_cases c <;>
            simpa [φH, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.single_apply, Fin.sum_univ_two] using h1)
        have hr1 : finrank K φH.range = 1 := by
          have hle1 : finrank K φH.range ≤ 1 := by have := Submodule.finrank_le φH.range; rwa [finrank_self] at this
          have hpos : finrank K φH.range ≠ 0 := fun h0 => hφ_ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
          omega
        have hrn := φH.finrank_range_add_finrank_ker
        rw [hr1, show φH.ker = orthH from rfl, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at hrn; omega
      let bOrth : Basis (Fin 3) K orthH := (Module.finBasis K orthH).reindex (finCongr hdim_orthH)
      let M_sl : Fin 3 → Matrix (Fin 2) (Fin 2) K := fun k => (bOrth k).1
      have hM_orth (k : Fin 3) : trace (H_bar.transpose * M_sl k) = 0 := (bOrth k).2
      have hM_li : LinearIndependent K M_sl :=
        bOrth.linearIndependent.map' orthH.subtype (Submodule.ker_subtype orthH)
      -- Embed `M : Matrix (Fin 2) (Fin 2) K` into `B_test ∈ PB_orth` via `B_emb M := R_B.inv * pad0 (Mᵀ) * Q_B.inv`!
      -- Check: `trace ((Q_B * X * R_B) * (R_B.inv * pad0 (Mᵀ) * Q_B.inv)) = trace (X * pad0 (Mᵀ))`!
      -- Wait: `trace (X * B_emb M) = trace ((Q_B.inv * X * R_B.inv) * pad0 (Mᵀ))`!
      let pad0 (M : Matrix (Fin 2) (Fin 2) K) : CR7Mat K :=
        Matrix.of fun r c => if hr : r = 0 then 0 else if hc : c = 0 then 0 else M ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
      let B_emb (M : Matrix (Fin 2) (Fin 2) K) : CR7Mat K := R_B.inv * pad0 (M.transpose) * Q_B.inv
      have hBemb_PB (k : Fin 3) : B_emb (M_sl k) ∈ PB_orth := by
        intro X hX
        have htr : trace (X * B_emb (M_sl k)) = trace ((Q_B.inv * X * R_B.inv) * pad0 (M_sl k).transpose) := by
          calc trace (X * (R_B.inv * pad0 (M_sl k).transpose * Q_B.inv))
              = trace ((X * R_B.inv * pad0 (M_sl k).transpose) * Q_B.inv) := by simp only [Matrix.mul_assoc]
            _ = trace (Q_B.inv * (X * R_B.inv * pad0 (M_sl k).transpose)) := Matrix.trace_mul_comm _ _
            _ = trace ((Q_B.inv * X * R_B.inv) * pad0 (M_sl k).transpose) := by simp only [Matrix.mul_assoc]
        rw [htr]
        have htr_pad (Y : CR7Mat K) :
            trace (Y * pad0 (M_sl k).transpose) = trace ((Matrix.of fun r c : Fin 2 => Y r.succ c.succ).transpose * M_sl k) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pad0, Matrix.of_apply,
            Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two]
          simp [Fin.succ_ne_zero, Fin.isValue]; ring
        obtain ⟨p, hp, bo, hbo, rfl⟩ := Submodule.mem_sup.mp hX
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add]
        -- `bo ∈ B_O = fixedColumnSpace y_star`, so `Q_B.inv * bo * R_B.inv` only has row 0 nonzero!
        have hbo0 : trace ((Q_B.inv * bo * R_B.inv) * pad0 (M_sl k).transpose) = 0 := by
          obtain ⟨f, rfl⟩ := hBO_eq_col ▸ hbo
          have hQy : Q_B.inv *ᵥ y_star = Pi.single 0 (1 : K) := by
            have h1 : Q_B.val *ᵥ Pi.single 0 (1 : K) = y_star := by ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, ← hQB0]
            rw [← h1, Matrix.mulVec_mulVec, Q_B.inv_val, Matrix.one_mulVec]
          change trace ((Q_B.inv * vecMulVec y_star f * R_B.inv) * pad0 (M_sl k).transpose) = 0
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hQy, htr_pad]
          have h0 : (Matrix.of fun r c : Fin 2 => vecMulVec (Pi.single 0 (1 : K)) (f ᵥ* R_B.inv) r.succ c.succ) = 0 := by
            ext r c; simp [vecMulVec_apply, Pi.single_apply, Fin.succ_ne_zero]
          rw [h0, Matrix.transpose_zero, Matrix.zero_mul, trace_zero]
        -- `p ∈ P = B_s ⊔ span {H}`!
        rw [hP_eq] at hp
        obtain ⟨bs, ⟨q, hq⟩, e, heE, rfl⟩ := Submodule.mem_sup.mp hp
        change vecMulVec q s = bs at hq; rw [← hq]
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hE_spanH ▸ heE)
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, hbo0, add_zero]
        have hbs0 : trace ((Q_B.inv * vecMulVec q s * R_B.inv) * pad0 (M_sl k).transpose) = 0 := by
          have hRs : s ᵥ* R_B.inv = Pi.single 0 (1 : K) := by
            have h1 : Pi.single 0 (1 : K) ᵥ* R_B.val = s := by
              ext c; simp [R_B, R_mat, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            rw [← h1, Matrix.vecMul_vecMul, R_B.val_inv, Matrix.vecMul_one]
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hRs, htr_pad]
          have h0 : (Matrix.of fun r c : Fin 2 => vecMulVec (Q_B.inv *ᵥ q) (Pi.single 0 (1 : K)) r.succ c.succ) = 0 := by
            ext r c; simp [vecMulVec_apply, Pi.single_apply, Fin.succ_ne_zero]
          rw [h0, Matrix.transpose_zero, Matrix.zero_mul, trace_zero]
        rw [hbs0, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, htr_pad]
        change t • trace (H_bar.transpose * M_sl k) = 0
        rw [hM_orth k, smul_zero]
      -- Now plug substituted `A'(q)` and `C'(p)` into `hPB_trace` for `p, q : Fin 2 × Fin 3`!
      -- Specifically: `A₀ (r, x) := Q_B.val * vecMulVec (Pi.single r.succ 1) (Pi.single x 1)`
      -- and `C₀ (c, y) := vecMulVec (Pi.single y 1) (Pi.single c.succ 1) * R_B.val`!
      -- Check `trace (C₀(c, y) * B_emb (M_sl k) * A₀(r, x)) = if y = x then M_sl k r c else 0`!!
      let A₀ : Fin 2 × Fin 3 → CR7Mat K := fun q => Q_B.val * vecMulVec (Pi.single q.1.succ 1) (Pi.single q.2 1)
      let C₀ : Fin 2 × Fin 3 → CR7Mat K := fun p => vecMulVec (Pi.single p.2 1) (Pi.single p.1.succ 1) * R_B.val
      let A' : Fin 2 × Fin 3 → CR7Mat K := fun q =>
        A₀ q - ∑ l : S_u, trace (alg.U l.1.1.1.1 * A₀ q) • vecMulVec y_star (p_u l)
      let C' : Fin 2 × Fin 3 → CR7Mat K := fun p =>
        C₀ p - ∑ l : S_v_sub, trace (alg.W l.1.1.1.1.1 * C₀ p) • vecMulVec (w_v l) s
      have hA'_kill (l : S_u) (q : Fin 2 × Fin 3) : trace (alg.U l.1.1.1.1 * A' q) = 0 := by
        dsimp only [A']
        rw [Matrix.mul_sub, trace_sub, Matrix.mul_sum, trace_sum]
        rw [Finset.sum_eq_single l]
        · rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec_cr7, dotProduct_comm,
            show alg.U l.1.1.1.1 *ᵥ y_star = a_ext l.1 from rfl, hp_u l l, if_pos rfl,
            smul_eq_mul, mul_one, sub_self]
        · intro m _ hml
          rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec_cr7, dotProduct_comm,
            show alg.U l.1.1.1.1 *ᵥ y_star = a_ext l.1 from rfl, hp_u l m, if_neg hml.symm,
            smul_eq_mul, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ l))
      have hC'_kill (l : S_v_sub) (p : Fin 2 × Fin 3) : trace (alg.W l.1.1.1.1.1 * C' p) = 0 := by
        dsimp only [C']
        rw [Matrix.mul_sub, trace_sub, Matrix.mul_sum, trace_sum]
        rw [Finset.sum_eq_single l]
        · rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec,
            show s ᵥ* alg.W l.1.1.1.1.1 = c_ext l.1.1 from rfl, hw_v l l, if_pos rfl,
            smul_eq_mul, mul_one, sub_self]
        · intro m _ hml
          rw [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec,
            show s ᵥ* alg.W l.1.1.1.1.1 = c_ext l.1.1 from rfl, hw_v l m, if_neg hml.symm,
            smul_eq_mul, mul_zero]
        · intro hm; exact False.elim (hm (Finset.mem_univ l))
      have hrep_final (k : Fin 3) (p q : Fin 2 × Fin 3) :
          (∑ j : S_final, trace (alg.V j.1.1.1.1 * B_emb (M_sl k)) *
            trace (alg.U j.1.1.1.1 * A' p) * trace (alg.W j.1.1.1.1 * C' q)) =
          if p.2 = q.2 then M_sl k p.1 q.1 else 0 := by
        have htr_eq := hPB_trace (A' p) (B_emb (M_sl k)) (C' q) (hBemb_PB k)
        have hLHS_eq : trace (C' q * B_emb (M_sl k) * A' p) = trace (C₀ q * B_emb (M_sl k) * A₀ p) := by
          have hBA : B_emb (M_sl k) * A' p = B_emb (M_sl k) * A₀ p := by
            dsimp only [A']; rw [Matrix.mul_sub, Matrix.mul_sum]
            have h0 : ∑ l : S_u, B_emb (M_sl k) * (trace (alg.U l.1.1.1.1 * A₀ p) • vecMulVec y_star (p_u l)) = 0 :=
              Finset.sum_eq_zero fun l _ => by
                rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hPB_kill_ystar _ (hBemb_PB k)]
                have : vecMulVec (0 : CR7Vec K) (p_u l) = 0 := by ext a b; simp [vecMulVec_apply]
                rw [this, smul_zero]
            rw [h0, sub_zero]
          have hCB : C' q * B_emb (M_sl k) = C₀ q * B_emb (M_sl k) := by
            dsimp only [C']; rw [Matrix.sub_mul, Finset.sum_mul]
            have h0 : ∑ l : S_v_sub, (trace (alg.W l.1.1.1.1.1 * C₀ q) • vecMulVec (w_v l) s) * B_emb (M_sl k) = 0 :=
              Finset.sum_eq_zero fun l _ => by
                rw [Matrix.smul_mul, vecMulVec_mul_cr7, hPB_kill_s _ (hBemb_PB k)]
                have : vecMulVec (w_v l) (0 : CR7Vec K) = 0 := by ext a b; simp [vecMulVec_apply]
                rw [this, smul_zero]
            rw [h0, sub_zero]
          rw [Matrix.mul_assoc, hBA, ← Matrix.mul_assoc, hCB]
        have htarget : trace (C₀ q * B_emb (M_sl k) * A₀ p) = if p.2 = q.2 then M_sl k p.1 q.1 else 0 := by
          have hprod : C₀ q * B_emb (M_sl k) * A₀ p =
              vecMulVec (Pi.single q.2 1) (Pi.single q.1.succ 1) * pad0 (M_sl k).transpose *
                vecMulVec (Pi.single p.1.succ 1) (Pi.single p.2 1) := by
            dsimp only [C₀, B_emb, A₀]
            calc (vecMulVec (Pi.single q.2 1) (Pi.single q.1.succ 1) * R_B.val) *
                  (R_B.inv * pad0 (M_sl k).transpose * Q_B.inv) *
                  (Q_B.val * vecMulVec (Pi.single p.1.succ 1) (Pi.single p.2 1))
                = vecMulVec (Pi.single q.2 1) (Pi.single q.1.succ 1) * (R_B.val * R_B.inv) *
                  pad0 (M_sl k).transpose * (Q_B.inv * Q_B.val) *
                  vecMulVec (Pi.single p.1.succ 1) (Pi.single p.2 1) := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [R_B.val_inv, Q_B.inv_val]; simp
          rw [hprod, Matrix.mul_assoc, Matrix.mul_vecMulVec, vecMulVec_mul_cr7, vecMul_vecMulVec_cr7,
            Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, single_dotProduct, one_mul,
            Matrix.mulVec_single_one, Matrix.col_apply]
          have hpad : pad0 (M_sl k).transpose q.1.succ p.1.succ = M_sl k p.1 q.1 := by
            simp [pad0, Fin.succ_ne_zero, Matrix.transpose_apply]
          rw [hpad, single_dotProduct, one_mul]; by_cases hpq : p.2 = q.2 <;> simp [hpq, Pi.single_apply, eq_comm]
        have hsum_drop : (∑ j : G_rem, trace (alg.U j.1.1.1 * A' p) * trace (alg.V j.1.1.1 * B_emb (M_sl k)) *
            trace (alg.W j.1.1.1 * C' q)) =
            ∑ j : S_final, trace (alg.V j.1.1.1.1 * B_emb (M_sl k)) *
              trace (alg.U j.1.1.1.1 * A' p) * trace (alg.W j.1.1.1.1 * C' q) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (S_u ∪ S_v))]
          have hkill_uv : ∑ j ∈ S_u ∪ S_v,
              trace (alg.U j.1.1.1 * A' p) * trace (alg.V j.1.1.1 * B_emb (M_sl k)) *
                trace (alg.W j.1.1.1 * C' q) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            rcases Finset.mem_union.mp hj with hjU | hjV
            · rw [hA'_kill ⟨j, hjU⟩ p, zero_mul, zero_mul]
            · obtain ⟨⟨j', hj'⟩, hj'V, rfl⟩ := Finset.mem_map.mp hjV
              change trace (alg.U j'.1.1.1 * A' p) * trace (alg.V j'.1.1.1 * B_emb (M_sl k)) *
                trace (alg.W j'.1.1.1 * C' q) = 0
              rw [hC'_kill ⟨⟨j', hj'⟩, hj'V⟩ q, mul_zero]
          rw [hkill_uv, add_zero, ← Finset.sum_attach S_final]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [← hsum_drop, ← htr_eq, hLHS_eq, htarget]
      have hge9 := cr7_quotient_rank_nine_of_H_bar (S := S_final) H_bar hH_bar_ne M_sl hM_orth hM_li
        (fun (j : S_final) k => trace (alg.V j.1.1.1.1 * B_emb (M_sl k)))
        (fun (j : S_final) p => trace (alg.U j.1.1.1.1 * A' p))
        (fun (j : S_final) q => trace (alg.W j.1.1.1.1 * C' q))
        hrep_final
      rw [Fintype.card_coe] at hge9
      omega
    -- Step 5B-3: Verify `2 ≤ q_val + u_val`, `q_val < 2 → 1 ≤ v_val`, and `q_val = 2 → Q_zero ⊆ crossSubspace s y_star`,
    -- then apply `W59.seven_plane_common_input_eleven_excluded`!
    have hF2 : 2 ≤ q_val + u_val := by
      have hsp_split : Submodule.span K (Set.range (fun j : G_ex => alg.U j.1.1 *ᵥ y_star)) =
          Submodule.span K (Set.range (fun j : Q_zero => alg.U j.1.1.1 *ᵥ y_star)) ⊔
          Submodule.span K (Set.range a_ext) := by
        apply le_antisymm
        · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩
          by_cases hj : alg.V j.1.1 ∈ P ⊔ B_O
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩)
        · exact sup_le (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩))
            (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩))
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span K (Set.range (fun j : Q_zero => alg.U j.1.1.1 *ᵥ y_star)))
        (Submodule.span K (Set.range a_ext))
      have hq_le : finrank K (Submodule.span K (Set.range (fun j : Q_zero => alg.U j.1.1.1 *ᵥ y_star))) ≤ q_val := by
        have := finrank_range_le_card (R := K) (fun j : Q_zero => alg.U j.1.1.1 *ᵥ y_star)
        rwa [Fintype.card_coe] at this
      rw [← hsp_split, hGex_a_span_F, hF] at hsup
      change 2 + finrank K _ = finrank K (Submodule.span K (Set.range (fun j : Q_zero => alg.U j.1.1.1 *ᵥ y_star))) + u_val at hsup
      omega
    have hv_ge : q_val < 2 → 1 ≤ v_val := by
      intro hqlt; by_contra hv0
      have hv_eq0 : v_val = 0 := by omega
      have hcext0 : ∀ j : G_rem, c_ext j = 0 := fun j => by
        have hbot : Submodule.span K (Set.range c_ext) = ⊥ := Submodule.finrank_eq_zero.mp hv_eq0
        exact (Submodule.mem_bot K).mp (by rw [← hbot]; exact Submodule.subset_span ⟨j, rfl⟩)
      have hφ_le_Q : φ_s.range ≤ Submodule.span K (Set.range (fun j : Q_zero => alg.V j.1.1.1)) := by
        rintro _ ⟨y, rfl⟩; rw [hφs_formula y]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hj : alg.V j.1.1 ∈ P ⊔ B_O
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩)
        · have hjR : j ∈ G_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have htr0 : trace (alg.W j.1.1 * vecMulVec x_star s) = 0 := by
            rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec,
              show s ᵥ* alg.W j.1.1 = c_ext ⟨j, hjR⟩ from rfl, hcext0 ⟨j, hjR⟩, zero_dotProduct]
          rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _
      have hm := (Submodule.finrank_mono hφ_le_Q).trans (finrank_range_le_card (R := K) (fun j : Q_zero => alg.V j.1.1.1))
      rw [hφs_rng2, Fintype.card_coe] at hm; dsimp only [q_val] at hqlt; omega
    let Q2_I : Set I := (fun j : G_ex => j.1.1) '' (Q_zero : Set G_ex)
    have hQ2_card : q_val = 2 → Q2_I.ncard = 2 := fun hq2 => by
      have hinj : Function.Injective (fun j : G_ex => j.1.1) := fun _ _ h => Subtype.ext (Subtype.ext h)
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]; exact hq2
    have hdisj_NQ : Disjoint N_set Q2_I := by
      rw [Set.disjoint_left]; rintro i hiN ⟨j, _, rfl⟩; exact j.1.2 (hN_sub hiN)
    have hdisj_OQ : Disjoint O_I Q2_I := by
      rw [Set.disjoint_left]; rintro _ ⟨j1, hj1O, rfl⟩ ⟨j2, _, hj2eq⟩
      have h1 : j1 = j2.1 := Subtype.ext hj2eq.symm
      exact (Finset.mem_filter.mp hj1O).2 (by rw [h1]; exact (Finset.mem_filter.mp j2.2).2)
    have hsub_cross : q_val = 2 → N_set ∪ O_I ∪ Q2_I ⊆ {i : I | alg.V i ∈ crossSubspace s y_star} := by
      intro hq2
      have hv0 : v_val = 0 := by omega
      have hcext0 : ∀ j : G_rem, c_ext j = 0 := fun j => by
        have hbot : Submodule.span K (Set.range c_ext) = ⊥ := Submodule.finrank_eq_zero.mp hv0
        exact (Submodule.mem_bot K).mp (by rw [← hbot]; exact Submodule.subset_span ⟨j, rfl⟩)
      have hφ_le_Q : φ_s.range ≤ Submodule.span K (Set.range (fun j : Q_zero => alg.V j.1.1.1)) := by
        rintro _ ⟨y, rfl⟩; rw [hφs_formula y]
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hj : alg.V j.1.1 ∈ P ⊔ B_O
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, rfl⟩)
        · have hjR : j ∈ G_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have htr0 : trace (alg.W j.1.1 * vecMulVec x_star s) = 0 := by
            rw [trace_mul_vecMulVec_cr7, Matrix.dotProduct_mulVec,
              show s ᵥ* alg.W j.1.1 = c_ext ⟨j, hjR⟩ from rfl, hcext0 ⟨j, hjR⟩, zero_dotProduct]
          rw [htr0, zero_mul, zero_smul]; exact Submodule.zero_mem _
      have hφ_eq_Q : φ_s.range = Submodule.span K (Set.range (fun j : Q_zero => alg.V j.1.1.1)) :=
        Submodule.eq_of_le_of_finrank_eq hφ_le_Q (le_antisymm (Submodule.finrank_mono hφ_le_Q) (calc
          finrank K (Submodule.span K (Set.range (fun j : Q_zero => alg.V j.1.1.1))) ≤ Fintype.card Q_zero :=
            finrank_range_le_card (R := K) (fun j : Q_zero => alg.V j.1.1.1)
          _ = Q_zero.card := Fintype.card_coe Q_zero
          _ = 2 := hq2
          _ = finrank K φ_s.range := hφs_rng2.symm))
      -- Every `M ∈ φ_s.range` satisfies `M = vecMulVec y s - (B_O part) ∈ B_s ⊔ B_O = crossSubspace s y_star`!
      have hφ_le_cross : φ_s.range ≤ crossSubspace s y_star := by
        rintro _ ⟨y, rfl⟩
        have hBO_part : vecMulVec y s - P2 none (vecMulVec y s) ∈ B_O := by
          have h1 : vecMulVec y s - P2 none (vecMulVec y s) = ∑ h : OrdDirs, P2 (some h) (vecMulVec y s) := by
            have hs' := hP2_sum (vecMulVec y s); rw [Fintype.sum_option] at hs'
            conv_lhs => arg 1; rw [← hs']
            exact add_sub_cancel_left _ _
          rw [h1]; exact Submodule.sum_mem _ fun h _ => Submodule.mem_iSup_of_mem h (hP2_mem (some h) _)
        obtain ⟨f, hf⟩ := hBO_eq_col ▸ hBO_part
        change vecMulVec y_star f = vecMulVec y s - P2 none (vecMulVec y s) at hf
        refine ⟨-f, y, ?_⟩
        change P2 none (vecMulVec y s) = vecMulVec y_star (-f) + vecMulVec y s
        have h1 : P2 none (vecMulVec y s) = vecMulVec y s - vecMulVec y_star f := by
          rw [hf]; abel
        rw [h1]; ext r c; simp [vecMulVec_apply]; ring
      refine Set.union_subset (Set.union_subset hN_in_cross hOI_in_cross) ?_
      rintro _ ⟨j, hjQ, rfl⟩
      exact hφ_le_cross (hφ_eq_Q.symm ▸ Submodule.subset_span ⟨⟨j, hjQ⟩, rfl⟩)
    exact seven_plane_common_input_eleven_excluded q_val u_val v_val hjoint hF2 hv_ge
      {i : I | alg.V i ∈ crossSubspace s y_star} N_set O_I Q2_I
      hdisj_NO hdisj_NQ hdisj_OQ hN3 hOI_card3 hQ2_card hsub_cross
      (alg.rotate.rotate.cross_subspace_capacity_le_seven hl s y_star hs hy_star_ne)

#print axioms seven_plane_common_row_excluded

end CommonRow7Helpers

end MMRank.ExactAlgorithm