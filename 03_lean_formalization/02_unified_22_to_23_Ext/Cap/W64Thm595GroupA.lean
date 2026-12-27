import Cap.W64Thm595GroupCases

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module

private theorem pivot_exit_w64 (k X : Type*) [Field k] [AddCommGroup X] [Module k X]
    [Module.Finite k X] (p : X →ₗ[k] (Fin 2 → k)) (h : finrank k X = 2) :
    Function.Surjective p ∨ p.ker ≠ ⊥ := by
  by_cases hp : p.ker = ⊥
  · left
    have he : finrank k X = finrank k (Fin 2 → k) := by
      rw [h,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (LinearMap.ker_eq_bot.mp hp)
  · exact Or.inr hp

open scoped Classical BigOperators

universe uK

section GroupABExclusionsW64

variable {K : Type uK} [Field K]

/-- Conjugating `(U, V, W)` by `(PX, PY, PZ) ∈ GL₃(K)³` preserves exactness on `MMRank.ExactAlgorithm`. -/
def tripleConjAlgW64 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (PX PY PZ : (Matrix (Fin 3) (Fin 3) K)ˣ) :
    ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I where
  U i := (↑PX : Matrix (Fin 3) (Fin 3) K) * alg.U i * (↑(PY⁻¹) : Matrix (Fin 3) (Fin 3) K)
  V i := (↑PY : Matrix (Fin 3) (Fin 3) K) * alg.V i * (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K)
  W i := (↑PZ : Matrix (Fin 3) (Fin 3) K) * alg.W i * (↑(PX⁻¹) : Matrix (Fin 3) (Fin 3) K)
  exact_formula A B := by
    let PXm : Matrix (Fin 3) (Fin 3) K := ↑PX; let PXim : Matrix (Fin 3) (Fin 3) K := ↑(PX⁻¹)
    let PYm : Matrix (Fin 3) (Fin 3) K := ↑PY; let PYim : Matrix (Fin 3) (Fin 3) K := ↑(PY⁻¹)
    let PZm : Matrix (Fin 3) (Fin 3) K := ↑PZ; let PZim : Matrix (Fin 3) (Fin 3) K := ↑(PZ⁻¹)
    have hU : ∀ i, trace ((PXm * alg.U i * PYim) * A) = trace (alg.U i * (PYim * A * PXm)) := fun i => by
      simp only [Matrix.mul_assoc]; rw [trace_mul_comm PXm]
      simp only [Matrix.mul_assoc]
    have hV : ∀ i, trace ((PYm * alg.V i * PZim) * B) = trace (alg.V i * (PZim * B * PYm)) := fun i => by
      simp only [Matrix.mul_assoc]; rw [trace_mul_comm PYm]
      simp only [Matrix.mul_assoc]
    have he := alg.exact_formula (PYim * A * PXm) (PZim * B * PYm)
    change (PZim * B * PYm) * (PYim * A * PXm) = ∑ i, _ • alg.W i at he
    have hlhs : PZm * ((PZim * B * PYm) * (PYim * A * PXm)) * PXim = B * A := by
      have hX : PXm * PXim = 1 := Units.mul_inv PX
      have hY : PYm * PYim = 1 := Units.mul_inv PY
      have hZ : PZm * PZim = 1 := Units.mul_inv PZ
      calc PZm * ((PZim * B * PYm) * (PYim * A * PXm)) * PXim
          = ((PZm * PZim) * B * (PYm * PYim) * A) * (PXm * PXim) := by simp only [Matrix.mul_assoc]
        _ = B * A := by rw [hZ, hY, hX, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    have hrhs := congrArg (fun M => PZm * M * PXim) he
    rw [hlhs] at hrhs; rw [hrhs]
    change (PZm * ∑ i, (trace (alg.U i * (PYim * A * PXm)) * trace (alg.V i * (PZim * B * PYm))) • alg.W i) * PXim = _
    rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← hU i, ← hV i]

private lemma trace_mul_vecMulVec_w64b (M : Matrix (Fin 3) (Fin 3) K) (a b : Fin 3 → K) :
    trace (M * vecMulVec a b) = b ⬝ᵥ (M *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma trace_vecMulVec_mul_w64b (a b : Fin 3 → K) (M : Matrix (Fin 3) (Fin 3) K) :
    trace (vecMulVec a b * M) = b ⬝ᵥ (M *ᵥ a) := by
  rw [trace_mul_comm, trace_mul_vecMulVec_w64b]

private lemma trace_vecMulVec_mul_vecMul_w64b (a b : Fin 3 → K) (M : Matrix (Fin 3) (Fin 3) K) :
    trace (vecMulVec a b * M) = a ⬝ᵥ (b ᵥ* M) := by
  rw [trace_vecMulVec_mul_w64b]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma trace_transpose_mul_w64b (M N : Matrix (Fin 3) (Fin 3) K) :
    trace (M.transpose * N) = trace (M * N.transpose) := by
  rw [← Matrix.trace_transpose (M.transpose * N), Matrix.transpose_mul, Matrix.transpose_transpose, trace_mul_comm]

lemma span_three_single_finrank_w64 (p₀ p₁ p₂ : Fin 3 × Fin 3)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    finrank K (Submodule.span K ({Matrix.single p₀.1 p₀.2 (1 : K),
      Matrix.single p₁.1 p₁.2 1, Matrix.single p₂.1 p₂.2 1} : Set (Matrix (Fin 3) (Fin 3) K))) = 3 := by
  let S_sing : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
    ![Matrix.single p₀.1 p₀.2 1, Matrix.single p₁.1 p₁.2 1, Matrix.single p₂.1 p₂.2 1]
  have hli : LinearIndependent K S_sing := by
    rw [Fintype.linearIndependent_iff]; intro f hf k
    have hev : ∀ p : Fin 3 × Fin 3, (∑ i : Fin 3, f i • S_sing i) p.1 p.2 = 0 := fun p => by rw [hf]; rfl
    have hev' : ∀ p : Fin 3 × Fin 3, f 0 * (if p₀.1 = p.1 ∧ p₀.2 = p.2 then 1 else 0) +
        f 1 * (if p₁.1 = p.1 ∧ p₁.2 = p.2 then 1 else 0) +
        f 2 * (if p₂.1 = p.1 ∧ p₂.2 = p.2 then 1 else 0) = 0 := fun p => by
      simpa [S_sing, Fin.sum_univ_three, Matrix.single_apply] using (hev p)
    have h01' : ¬ (p₀.1 = p₁.1 ∧ p₀.2 = p₁.2) := fun h => h01 (Prod.ext h.1 h.2)
    have h02' : ¬ (p₀.1 = p₂.1 ∧ p₀.2 = p₂.2) := fun h => h02 (Prod.ext h.1 h.2)
    have h12' : ¬ (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) := fun h => h12 (Prod.ext h.1 h.2)
    have h10' : ¬ (p₁.1 = p₀.1 ∧ p₁.2 = p₀.2) := fun h => h01 (Prod.ext h.1 h.2).symm
    have h20' : ¬ (p₂.1 = p₀.1 ∧ p₂.2 = p₀.2) := fun h => h02 (Prod.ext h.1 h.2).symm
    have h21' : ¬ (p₂.1 = p₁.1 ∧ p₂.2 = p₁.2) := fun h => h12 (Prod.ext h.1 h.2).symm
    fin_cases k
    · simpa [h10', h20'] using (hev' p₀)
    · simpa [h01', h21'] using (hev' p₁)
    · simpa [h02', h12'] using (hev' p₂)
  have hset : ({Matrix.single p₀.1 p₀.2 (1 : K), Matrix.single p₁.1 p₁.2 1,
      Matrix.single p₂.1 p₂.2 1} : Set (Matrix (Fin 3) (Fin 3) K)) = Set.range S_sing := by
    ext M; constructor
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [S_sing]
  rw [hset, finrank_span_eq_card hli, Fintype.card_fin]

lemma span_surj_row_ge3_w64 (W_span : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (f : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) K) (hf_mem : ∀ u, f u ∈ W_span)
    (r : Fin 3) (hf_row : ∀ u : Fin 3 → K, (f u) r = u) :
    3 ≤ finrank K W_span := by
  let proj : W_span →ₗ[K] (Fin 3 → K) :=
    { toFun := fun M => M.1 r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun u => ⟨⟨f u, hf_mem u⟩, hf_row u⟩
  have h3 := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3

lemma row_of_mul_rowsB3_w64 (A : Matrix (Fin 3) (Fin 3) K) (b₀ b₁ : Fin 3 → K) (r : Fin 3) :
    (A * rowsB3W64 b₀ b₁) r = A r 0 • b₀ + A r 1 • b₁ := by
  ext c; simp [Matrix.mul_apply, rowsB3W64, Fin.sum_univ_three]

lemma span_col_basis_row_maps_w64 {S_sub : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (hdim3 : finrank K S_sub ≤ 3) (f : (Fin 3 → K) → Matrix (Fin 3) (Fin 3) K)
    (hf_lin : ∃ L : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K, (∀ u, L u = f u) ∧ ∀ u, f u ∈ S_sub)
    (r₀ : Fin 3) (hf_r0 : ∀ u, (f u) r₀ = u) :
    ∃ Φ : Fin 3 → (Fin 3 → K) →ₗ[K] (Fin 3 → K), ∀ M ∈ S_sub, ∀ r : Fin 3, M r = Φ r (M r₀) := by
  obtain ⟨L, hLf, hf_mem⟩ := hf_lin
  let L_cod : (Fin 3 → K) →ₗ[K] S_sub := L.codRestrict S_sub fun u => hLf u ▸ hf_mem u
  have hL_inj : Function.Injective L_cod := fun u₁ u₂ heq => by
    have h1 := congrArg (fun M : S_sub => M.1 r₀) heq
    change (L u₁) r₀ = (L u₂) r₀ at h1; rw [hLf, hLf, hf_r0, hf_r0] at h1; exact h1
  have hL_surj : Function.Surjective L_cod :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      have hle := LinearMap.finrank_le_finrank_of_injective hL_inj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle ⊢; omega)).mp hL_inj
  let Φ : Fin 3 → (Fin 3 → K) →ₗ[K] (Fin 3 → K) := fun r =>
    { toFun := fun u => (f u) r
      map_add' := fun u₁ u₂ => by rw [← hLf, ← hLf, ← hLf, map_add]; rfl
      map_smul' := fun c u => by rw [← hLf, ← hLf, map_smul]; rfl }
  refine ⟨Φ, fun M hM r => ?_⟩
  obtain ⟨u, hu⟩ := hL_surj ⟨M, hM⟩
  have hMu : M = f u := (congrArg Subtype.val hu).symm.trans (hLf u)
  rw [hMu, hf_r0 u]; rfl

/-- Shared `Lemma 59.4` + `Thm 59.1–59.3` bridge for `S1` normalized `(3, 3, 0)` partitions. -/
lemma thm59_5_shared_bridge_w64 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (G : Set I) (hG9 : G.ncard = 9)
    (G_part : Fin 3 → Set I) (hGp_sub : ∀ k, G_part k ⊆ G)
    (hGp_disj : Pairwise (fun k₁ k₂ => Disjoint (G_part k₁) (G_part k₂)))
    (hGp_card : ∀ k, (G_part k).ncard = 3)
    (aDir : Fin 3 → (Fin 3 → K))
    (hU_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ y : Fin 3 → K,
      alg.U i = vecMulVec (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k) y)
    (hV_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ w : Fin 3 → K, alg.V i = vecMulVec w (aDir k))
    (A_c : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hAc_le_A0 : ∀ A ∈ A_c, A *ᵥ Pi.single 2 (1 : K) = 0)
    (hAc_disj : A_c ⊓ Submodule.span K (Set.range fun k : Fin 3 =>
      vecMulVec (aDir k) (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k)) = ⊥) :
    let J := Gᶜ
    ∃ (U_J b_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K)
      (W_J : J → Matrix (Fin 3) (Fin 3) K) (v_J : J → (Fin 3 → K))
      (G_op : Fin 3 → Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K)
      (T_rem : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K),
      Fintype.card J = 12 ∧ (∀ t : J, v_J t ≠ 0) ∧
      finrank K (Fintype.linearCombination K W_J).ker = 3 ∧
      Function.Injective (fun (A : A_c) (t : J) => U_J t A.1) ∧
      (∀ A ∈ A_c, ∀ b : Fin 3 → K, (∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t) = 0) ∧
      (∀ b u : Fin 3 → K, ∃ x : J → K, (∀ t, v_J t ⬝ᵥ b = 0 → x t = 0) ∧ (∑ t, x t • W_J t) = vecMulVec u b) ∧
      (∀ A ∈ A_c, ∀ B, T_rem A B = ∑ t : J, (U_J t A * b_J t B) • W_J t) ∧
      (∀ A b₀ b₁, T_rem A (rowsB3W64 b₀ b₁) = A * rowsB3W64 b₀ b₁ - G_op 0 A b₀ - G_op 1 A b₁ - G_op 2 A (b₀ + b₁)) ∧
      (∀ k A v, ∃ vec : Fin 3 → K, ∀ r, (G_op k A v) r = aDir k r • vec) := by
  classical
  let sDir : Fin 3 → (Fin 3 → K) := ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1]
  let e₀ : Fin 3 → K := Pi.single 0 1; let e₁ : Fin 3 → K := Pi.single 1 1; let e₂ : Fin 3 → K := Pi.single 2 1
  let J : Set I := Gᶜ
  have hJ12 : Fintype.card J = 12 := by
    have hc := Set.ncard_add_ncard_compl G; rw [hG9, Nat.card_eq_fintype_card, hl] at hc
    have hc2 : (Gᶜ).ncard = Fintype.card J := (Set.fintypeCard_eq_ncard J).symm
    omega
  have hG_part_uni : G_part 0 ∪ G_part 1 ∪ G_part 2 = G := by
    have hsub : G_part 0 ∪ G_part 1 ∪ G_part 2 ⊆ G := Set.union_subset (Set.union_subset (hGp_sub 0) (hGp_sub 1)) (hGp_sub 2)
    have hcard : (G_part 0 ∪ G_part 1 ∪ G_part 2).ncard = 9 := by
      have hc1 := Set.ncard_union_eq (hGp_disj (by decide : (0 : Fin 3) ≠ 1)) (Set.toFinite _) (Set.toFinite _)
      have hc2 := Set.ncard_union_eq (Disjoint.union_left (hGp_disj (by decide : (0 : Fin 3) ≠ 2))
        (hGp_disj (by decide : (1 : Fin 3) ≠ 2))) (Set.toFinite _) (Set.toFinite _)
      rw [hc2, hc1, hGp_card 0, hGp_card 1, hGp_card 2]
    exact Set.eq_of_subset_of_ncard_le hsub (by rw [hG9, hcard]) (Set.toFinite G)
  have hG_card : Fintype.card G = 9 := by rw [Set.fintypeCard_eq_ncard, hG9]
  let eG : Fin 9 ≃ G := (Fintype.equivFinOfCardEq hG_card).symm
  have hk_ex : ∀ i : Fin 9, ∃ k : Fin 3, (eG i).1 ∈ G_part k := fun i => by
    have hi : (eG i).1 ∈ G_part 0 ∪ G_part 1 ∪ G_part 2 := hG_part_uni.symm ▸ (eG i).2
    rcases hi with (h0 | h1) | h2 <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩]
  let kOf : Fin 9 → Fin 3 := fun i => Classical.choose (hk_ex i)
  have hkOf_mem : ∀ i : Fin 9, (eG i).1 ∈ G_part (kOf i) := fun i => Classical.choose_spec (hk_ex i)
  let yOf : Fin 9 → (Fin 3 → K) := fun i => Classical.choose (hU_vec (kOf i) (eG i).1 (hkOf_mem i))
  have hyOf : ∀ i : Fin 9, alg.U (eG i).1 = vecMulVec (sDir (kOf i)) (yOf i) :=
    fun i => Classical.choose_spec (hU_vec (kOf i) (eG i).1 (hkOf_mem i))
  let wOf : Fin 9 → (Fin 3 → K) := fun i => Classical.choose (hV_vec (kOf i) (eG i).1 (hkOf_mem i))
  have hwOf : ∀ i : Fin 9, alg.V (eG i).1 = vecMulVec (wOf i) (aDir (kOf i)) :=
    fun i => Classical.choose_spec (hV_vec (kOf i) (eG i).1 (hkOf_mem i))
  let aG : Fin 9 → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun i =>
    { toFun := fun A => trace ((alg.W (eG i).1).transpose * A),
      map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by simp [Matrix.mul_smul, trace_smul] }
  let bG : Fin 9 → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun i =>
    { toFun := fun B => trace ((alg.U (eG i).1).transpose * B),
      map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by simp [Matrix.mul_smul, trace_smul] }
  let U_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun t =>
    { toFun := fun A => trace ((alg.W t.1).transpose * A),
      map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by simp [Matrix.mul_smul, trace_smul] }
  let b_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun t =>
    { toFun := fun B => trace ((alg.U t.1).transpose * B),
      map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by simp [Matrix.mul_smul, trace_smul] }
  let W_J : J → Matrix (Fin 3) (Fin 3) K := fun t => (alg.V t.1).transpose
  let u_J : J → (Fin 3 → K) := fun t => alg.W t.1 *ᵥ e₂
  let v_J : J → (Fin 3 → K) := fun t => e₂ ᵥ* alg.U t.1
  have hform_all : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      A * B = ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (aDir (kOf i)) (wOf i) +
              ∑ t : J, (U_J t A * b_J t B) • W_J t := fun A B => by
    have htr_vv : ∀ a b c d : Fin 3 → K, trace (vecMulVec a b * vecMulVec c d) = (b ⬝ᵥ c) * (d ⬝ᵥ a) := fun a b c d => by
      rw [trace_vecMulVec_mul_w64b]
      simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have he := congrArg Matrix.transpose (alg.rotate.rotate.exact_formula A.transpose B.transpose)
    change (B.transpose * A.transpose).transpose = _ at he
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at he
    rw [he, Coefficients.evaluate, Matrix.transpose_sum]; simp only [Matrix.transpose_smul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ G)]; congr 1
    · refine (Finset.sum_bij (fun i _ => (eG i).1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eG i).2⟩)
        (fun _ _ _ _ h => eG.injective (Subtype.ext h))
        (fun g hg => ⟨eG.symm ⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, by simp⟩) fun i _ => ?_).symm
      change (((alg.W (eG i).1).transpose * A).trace * ((alg.U (eG i).1).transpose * B).trace) •
        vecMulVec (aDir (kOf i)) (wOf i) =
        ((alg.W (eG i).1 * A.transpose).trace * (alg.U (eG i).1 * B.transpose).trace) • (alg.V (eG i).1).transpose
      rw [trace_transpose_mul_w64b (alg.W (eG i).1) A, trace_transpose_mul_w64b (alg.U (eG i).1) B, hwOf i, transpose_vecMulVec]
    · refine (Finset.sum_bij (fun t _ => t.1) (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        fun t _ => ?_).symm
      change (((alg.W t.1).transpose * A).trace * ((alg.U t.1).transpose * B).trace) • (alg.V t.1).transpose =
        ((alg.W t.1 * A.transpose).trace * (alg.U t.1 * B.transpose).trace) • (alg.V t.1).transpose
      rw [trace_transpose_mul_w64b (alg.W t.1) A, trace_transpose_mul_w64b (alg.U t.1) B]
  have hsDir_e2 : ∀ k : Fin 3, sDir k ⬝ᵥ e₂ = 0 := fun k => by
    fin_cases k <;> simp [sDir, e₂, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  have hG_kill_e2 : ∀ i : Fin 9, ∀ b : Fin 3 → K, bG i (vecMulVec e₂ b) = 0 := fun i b => by
    change trace ((alg.U (eG i).1).transpose * vecMulVec e₂ b) = 0
    rw [hyOf i, transpose_vecMulVec, trace_vecMulVec_mul_w64b]
    have hm : vecMulVec e₂ b *ᵥ yOf i = (b ⬝ᵥ yOf i) • e₂ := by
      ext r; simp only [Matrix.mulVec, vecMulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hm, dotProduct_smul, hsDir_e2, smul_zero]
  have hU_col2 : ∀ t : J, ∀ a : Fin 3 → K, U_J t (vecMulVec a e₂) = u_J t ⬝ᵥ a := fun t a => by
    change trace ((alg.W t.1).transpose * vecMulVec a e₂) = (alg.W t.1 *ᵥ e₂) ⬝ᵥ a
    rw [trace_mul_vecMulVec_w64b]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hV_row2 : ∀ t : J, ∀ b : Fin 3 → K, b_J t (vecMulVec e₂ b) = v_J t ⬝ᵥ b := fun t b => by
    change trace ((alg.U t.1).transpose * vecMulVec e₂ b) = (e₂ ᵥ* alg.U t.1) ⬝ᵥ b
    rw [trace_mul_vecMulVec_w64b]
    simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hv_nz := thm59_123_active_eq_twelve_w64 hJ12 aG bG (fun i => aDir (kOf i)) wOf U_J b_J W_J u_J v_J
    hform_all hG_kill_e2 hU_col2 hV_row2
  have hBe2 : ∀ b u : Fin 3 → K, ∃ x : J → K, (∀ t, v_J t ⬝ᵥ b = 0 → x t = 0) ∧ (∑ t, x t • W_J t) = vecMulVec u b := fun b u => by
    refine ⟨fun t => (u_J t ⬝ᵥ u) * (v_J t ⬝ᵥ b), fun t h0 => by dsimp only; rw [h0, mul_zero], ?_⟩
    have h := hform_all (vecMulVec u e₂) (vecMulVec e₂ b)
    have hlhs : vecMulVec u e₂ * vecMulVec e₂ b = vecMulVec u b := by ext r c; simp [Matrix.mul_apply, vecMulVec, e₂, Fin.sum_univ_three]
    have hg0 : (∑ i : Fin 9, (aG i (vecMulVec u e₂) * bG i (vecMulVec e₂ b)) • vecMulVec (aDir (kOf i)) (wOf i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hG_kill_e2 i b, mul_zero, zero_smul]
    rw [hlhs, hg0, zero_add] at h; rw [h]; exact Finset.sum_congr rfl fun t _ => by rw [hU_col2, hV_row2]
  have hker3 : finrank K (Fintype.linearCombination K W_J).ker = 3 := by
    let Φ_W : (J → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K := Fintype.linearCombination K W_J
    have hsurj : Function.Surjective Φ_W := fun M => by
      have hM : M = ∑ c : Fin 3, vecMulVec (M *ᵥ Pi.single c 1) (Pi.single c 1) := by
        ext r c; simp [Matrix.sum_apply, vecMulVec, Matrix.mulVec, dotProduct, Pi.single_apply]
      choose x _ hx using fun c : Fin 3 => hBe2 (Pi.single c 1) (M *ᵥ Pi.single c 1)
      refine ⟨∑ c : Fin 3, x c, ?_⟩
      change Fintype.linearCombination K W_J (∑ c : Fin 3, x c) = M
      rw [Fintype.linearCombination_apply, hM]
      simp_rw [Finset.sum_apply, Finset.sum_smul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => hx c
    have hd := Φ_W.finrank_range_add_finrank_ker
    have h9 : finrank K (Matrix (Fin 3) (Fin 3) K) = 9 := by
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin]
    dsimp only [Φ_W] at hd
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, h9,
      Module.finrank_fintype_fun_eq_card, hJ12] at hd; omega
  have hrel_Ac : ∀ A ∈ A_c, ∀ b : Fin 3 → K, (∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t) = 0 := fun A hA b => by
    have h := hform_all A (vecMulVec e₂ b)
    have hlhs : A * vecMulVec e₂ b = 0 := by
      ext r c; have hAe := congrFun (hAc_le_A0 A hA) r
      simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.zero_apply] at hAe ⊢
      calc ∑ k : Fin 3, A r k * (e₂ k * b c) = (∑ k : Fin 3, A r k * e₂ k) * b c := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [show (∑ k : Fin 3, A r k * e₂ k) = (A *ᵥ e₂) r from rfl, hAe, zero_mul]
    have hg0 : (∑ i : Fin 9, (aG i A * bG i (vecMulVec e₂ b)) • vecMulVec (aDir (kOf i)) (wOf i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hG_kill_e2 i b, mul_zero, zero_smul]
    rw [hlhs, hg0, zero_add] at h
    calc (∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t)
        = ∑ t : J, (U_J t A * b_J t (vecMulVec e₂ b)) • W_J t := Finset.sum_congr rfl fun t _ => by rw [hV_row2]
      _ = 0 := h.symm
  have hU_inj : Function.Injective (fun (A : A_c) (t : J) => U_J t A.1) := fun A₁ A₂ heq => by
    rw [← sub_eq_zero]; apply Subtype.ext; change A₁.1 - A₂.1 = 0
    have hU0 : ∀ t : J, U_J t (A₁.1 - A₂.1) = 0 := fun t => by
      rw [map_sub, sub_eq_zero]; exact congrFun heq t
    let A := A₁.1 - A₂.1; have hA_mem : A ∈ A_c := A_c.sub_mem A₁.2 A₂.2
    let lam : Fin 3 → K := fun k => ∑ i : Fin 9, if kOf i = k then aG i A * (wOf i ⬝ᵥ e₀) * (yOf i ⬝ᵥ e₀) else 0
    have hA_eq : A = ∑ k : Fin 3, lam k • vecMulVec (aDir k) (sDir k) := by
      ext r c; fin_cases c
      · have h := congrFun ((hform_all A (vecMulVec e₀ e₀)) |> congrArg (fun M => M *ᵥ e₀)) r
        have hlhs : ((A * vecMulVec e₀ e₀) *ᵥ e₀) r = A r 0 := by
          simp [Matrix.mulVec, Matrix.mul_apply, vecMulVec, dotProduct, e₀, Fin.sum_univ_three]
        have hj0 : (∑ t : J, (U_J t A * b_J t (vecMulVec e₀ e₀)) • W_J t) = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [hU0 t, zero_mul, zero_smul]
        rw [hj0, add_zero, Matrix.sum_mulVec] at h
        have hbG0 : ∀ i : Fin 9, bG i (vecMulVec e₀ e₀) = sDir (kOf i) 0 * (yOf i ⬝ᵥ e₀) := fun i => by
          change trace ((alg.U (eG i).1).transpose * vecMulVec e₀ e₀) = _
          rw [hyOf i, transpose_vecMulVec, trace_vecMulVec_mul_w64b]
          have hm : vecMulVec e₀ e₀ *ᵥ yOf i = (e₀ ⬝ᵥ yOf i) • e₀ := by
            ext q; simp only [Matrix.mulVec, vecMulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hm, dotProduct_smul, smul_eq_mul, dotProduct_comm e₀]
          simp [dotProduct, e₀, Fin.sum_univ_three]; ring
        have hm0 : ∀ i : Fin 9, (vecMulVec (aDir (kOf i)) (wOf i) *ᵥ e₀) r = aDir (kOf i) r * (wOf i ⬝ᵥ e₀) := fun i => by
          simp [Matrix.mulVec, vecMulVec, dotProduct, Finset.mul_sum, mul_assoc]
        calc A r 0 = ((A * vecMulVec e₀ e₀) *ᵥ e₀) r := hlhs.symm
          _ = ∑ i : Fin 9, (aG i A * (sDir (kOf i) 0 * (yOf i ⬝ᵥ e₀))) * (aDir (kOf i) r * (wOf i ⬝ᵥ e₀)) := by
            rw [h]; simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hbG0, hm0]
          _ = ∑ k : Fin 3, ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => kOf i = k),
              (aG i A * (wOf i ⬝ᵥ e₀) * (yOf i ⬝ᵥ e₀)) * (aDir (kOf i) r * sDir (kOf i) 0) := by
            rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 3)))
              (fun i _ => Finset.mem_univ (kOf i))]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ k : Fin 3, lam k • vecMulVec (aDir k) (sDir k)) r 0 := by
            simp only [lam, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Matrix.of_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by split_ifs with hk <;> [rw [hk]; simp]
      · have h := congrFun ((hform_all A (vecMulVec e₁ e₀)) |> congrArg (fun M => M *ᵥ e₀)) r
        have hlhs : ((A * vecMulVec e₁ e₀) *ᵥ e₀) r = A r 1 := by
          simp [Matrix.mulVec, Matrix.mul_apply, vecMulVec, dotProduct, e₀, e₁, Fin.sum_univ_three]
        have hj0 : (∑ t : J, (U_J t A * b_J t (vecMulVec e₁ e₀)) • W_J t) = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [hU0 t, zero_mul, zero_smul]
        rw [hj0, add_zero, Matrix.sum_mulVec] at h
        have hbG1 : ∀ i : Fin 9, bG i (vecMulVec e₁ e₀) = sDir (kOf i) 1 * (yOf i ⬝ᵥ e₀) := fun i => by
          change trace ((alg.U (eG i).1).transpose * vecMulVec e₁ e₀) = _
          rw [hyOf i, transpose_vecMulVec, trace_vecMulVec_mul_w64b]
          have hm : vecMulVec e₁ e₀ *ᵥ yOf i = (e₀ ⬝ᵥ yOf i) • e₁ := by
            ext q; simp only [Matrix.mulVec, vecMulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hm, dotProduct_smul, smul_eq_mul, dotProduct_comm e₀]
          simp [dotProduct, e₁, Fin.sum_univ_three]; ring
        have hm0 : ∀ i : Fin 9, (vecMulVec (aDir (kOf i)) (wOf i) *ᵥ e₀) r = aDir (kOf i) r * (wOf i ⬝ᵥ e₀) := fun i => by
          simp [Matrix.mulVec, vecMulVec, dotProduct, Finset.mul_sum, mul_assoc]
        calc A r 1 = ((A * vecMulVec e₁ e₀) *ᵥ e₀) r := hlhs.symm
          _ = ∑ i : Fin 9, (aG i A * (sDir (kOf i) 1 * (yOf i ⬝ᵥ e₀))) * (aDir (kOf i) r * (wOf i ⬝ᵥ e₀)) := by
            rw [h]; simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hbG1, hm0]
          _ = ∑ k : Fin 3, ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => kOf i = k),
              (aG i A * (wOf i ⬝ᵥ e₀) * (yOf i ⬝ᵥ e₀)) * (aDir (kOf i) r * sDir (kOf i) 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 3)))
              (fun i _ => Finset.mem_univ (kOf i))]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ k : Fin 3, lam k • vecMulVec (aDir k) (sDir k)) r 1 := by
            simp only [lam, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Matrix.of_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by split_ifs with hk <;> [rw [hk]; simp]
      · have hA2 : A r 2 = 0 := by
          have hAe := congrFun (hAc_le_A0 A hA_mem) r
          simpa [Matrix.mulVec, dotProduct, e₂, Fin.sum_univ_three] using hAe
        have hs2 : ∀ k : Fin 3, sDir k 2 = 0 := fun k => by fin_cases k <;> simp [sDir]
        change A r 2 = (∑ k : Fin 3, lam k • vecMulVec (aDir k) (sDir k)) r 2
        rw [Matrix.sum_apply]; simp [hA2, Matrix.smul_apply, vecMulVec, hs2]
    have hbot : A ∈ A_c ⊓ Submodule.span K (Set.range fun k : Fin 3 => vecMulVec (aDir k) (sDir k)) :=
      ⟨hA_mem, hA_eq ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
    rwa [hAc_disj, Submodule.mem_bot] at hbot
  let G_op : Fin 3 → Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K := fun k =>
    { toFun := fun A =>
        { toFun := fun v => ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => kOf i = k),
            (aG i A * (yOf i ⬝ᵥ v)) • vecMulVec (aDir k) (wOf i)
          map_add' := fun _ _ => by simp [dotProduct_add, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun _ _ => by simp [dotProduct_smul, smul_eq_mul, Finset.smul_sum, smul_smul]; exact Finset.sum_congr rfl fun _ _ => by congr 1; ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by dsimp; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => by simp [map_smul, smul_smul]; congr 1; ring }
  let T_rem : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun A =>
        { toFun := fun B => A * B - ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (aDir (kOf i)) (wOf i)
          map_add' := fun _ _ => by simp [Matrix.mul_add, map_add, mul_add, add_smul, Finset.sum_add_distrib]; abel
          map_smul' := fun c B => by
            simp only [Matrix.mul_smul, map_smul, smul_eq_mul, RingHom.id_apply, smul_sub]; congr 1
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.add_mul, map_add, add_mul, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c A => LinearMap.ext fun B => by
        dsimp; rw [Matrix.smul_mul, smul_sub]; congr 1; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun _ _ => by simp only [map_smul, smul_eq_mul, smul_smul]; congr 1; ring }
  refine ⟨U_J, b_J, W_J, v_J, G_op, T_rem, hJ12, hv_nz, hker3, hU_inj, hrel_Ac, hBe2, ?_, ?_, ?_⟩
  · intro A _ B; exact sub_eq_iff_eq_add'.mpr (hform_all A B)
  · intro A b₀ b₁
    have hb_eq : ∀ i : Fin 9, bG i (rowsB3W64 b₀ b₁) =
        match kOf i with | 0 => yOf i ⬝ᵥ b₀ | 1 => yOf i ⬝ᵥ b₁ | 2 => yOf i ⬝ᵥ (b₀ + b₁) := fun i => by
      change trace ((alg.U (eG i).1).transpose * rowsB3W64 b₀ b₁) = _
      rw [hyOf i, transpose_vecMulVec, trace_vecMulVec_mul_vecMul_w64b]
      have hk_v : kOf i = 0 ∨ kOf i = 1 ∨ kOf i = 2 := by generalize kOf i = k; fin_cases k <;> simp
      have hrb : sDir (kOf i) ᵥ* rowsB3W64 b₀ b₁ = match kOf i with | 0 => b₀ | 1 => b₁ | 2 => b₀ + b₁ := by
        rcases hk_v with hk | hk | hk <;> rw [hk]
        · ext c; simp [sDir, Matrix.vecMul, dotProduct, rowsB3W64, Fin.sum_univ_three]
        · ext c; simp [sDir, Matrix.vecMul, dotProduct, rowsB3W64, Fin.sum_univ_three]
        · ext c; simp [sDir, Matrix.vecMul, dotProduct, rowsB3W64, Fin.sum_univ_three]
      rw [hrb]; rcases hk_v with hk | hk | hk <;> rw [hk] <;> simp [dotProduct_comm]
    have hsplit9 : (∑ i : Fin 9, (aG i A * bG i (rowsB3W64 b₀ b₁)) • vecMulVec (aDir (kOf i)) (wOf i)) =
        G_op 0 A b₀ + G_op 1 A b₁ + G_op 2 A (b₀ + b₁) := by
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 9)))
        (t := (Finset.univ : Finset (Fin 3)))
        (fun i _ => Finset.mem_univ (kOf i)) (fun i => (aG i A * bG i (rowsB3W64 b₀ b₁)) • vecMulVec (aDir (kOf i)) (wOf i))).symm
      rw [hpart, Fin.sum_univ_three]; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i hi => by rw [hb_eq i, (Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi => by rw [hb_eq i, (Finset.mem_filter.mp hi).2]
      · refine Finset.sum_congr rfl fun i hi => by rw [hb_eq i, (Finset.mem_filter.mp hi).2]
    change A * rowsB3W64 b₀ b₁ - ∑ i : Fin 9, _ = _; rw [hsplit9]; abel
  · intro k A v
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin 9 => kOf i = k), (aG i A * (yOf i ⬝ᵥ v)) • wOf i, fun r => ?_⟩
    ext c; simp only [G_op, LinearMap.coe_mk, AddHom.coe_mk, vecMulVec, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Arbitrary-`[Field K]` elimination of `Group A` (`S1+A1`: `sDir = [e₀,e₁,e₀+e₁]`, `aDir = [e₀,e₁,e₂]`). -/
theorem thm59_5_group_a_exclusion_w64 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (G : Set I) (hG9 : G.ncard = 9)
    (G_part : Fin 3 → Set I) (hGp_sub : ∀ k, G_part k ⊆ G)
    (hGp_disj : Pairwise (fun k₁ k₂ => Disjoint (G_part k₁) (G_part k₂)))
    (hGp_card : ∀ k, (G_part k).ncard = 3)
    (hU_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ y : Fin 3 → K,
      alg.U i = vecMulVec (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k) y)
    (hV_vec : ∀ k : Fin 3, ∀ i ∈ G_part k, ∃ w : Fin 3 → K,
      alg.V i = vecMulVec w (![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] k)) : False := by
  let aDir : Fin 3 → (Fin 3 → K) := ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
  let E01 : Matrix (Fin 3) (Fin 3) K := Matrix.single 0 1 1
  let E10 : Matrix (Fin 3) (Fin 3) K := Matrix.single 1 0 1
  let E20 : Matrix (Fin 3) (Fin 3) K := Matrix.single 2 0 1
  let A_c : Submodule K (Matrix (Fin 3) (Fin 3) K) := Submodule.span K {E01, E10, E20}
  have hAc3 : finrank K A_c = 3 := span_three_single_finrank_w64 (0, 1) (1, 0) (2, 0) (by decide) (by decide) (by decide)
  have hAc_A0 : ∀ A ∈ A_c, A *ᵥ Pi.single 2 (1 : K) = 0 := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> ext r <;> fin_cases r <;> simp [E01, E10, E20, Matrix.mulVec, dotProduct, Matrix.single_apply, Fin.sum_univ_three]
    | zero => ext r; simp
    | add _ _ _ _ ih1 ih2 => rw [Matrix.add_mulVec, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [Matrix.smul_mulVec, ih, smul_zero]
  have hAc_disj : A_c ⊓ Submodule.span K (Set.range fun k : Fin 3 =>
      vecMulVec (aDir k) (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k)) = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨hMc, hMp⟩
    have hc : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = M 2 1 := by
      clear hMc; induction hMp using Submodule.span_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; fin_cases k <;> simp [aDir, vecMulVec, Pi.single_apply]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
      | smul c _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
    have hc2 : ∀ r c : Fin 3, (r, c) ≠ (0, 1) → (r, c) ≠ (1, 0) → (r, c) ≠ (2, 0) → M r c = 0 := by
      clear hMp hc; induction hMc using Submodule.span_induction with
      | mem x hx => rcases hx with rfl | rfl | rfl <;> intro r c h01 h10 h20 <;> simp [E01, E10, E20, Matrix.single_apply] <;>
          exact fun hr hcc => by subst hr hcc; first | exact h01 rfl | exact h10 rfl | exact h20 rfl
      | zero => intros; rfl
      | add _ _ _ _ ih1 ih2 => intro r c h1 h2 h3; simp [ih1 r c h1 h2 h3, ih2 r c h1 h2 h3]
      | smul s _ _ ih => intro r c h1 h2 h3; simp [ih r c h1 h2 h3]
    have h21 : M 2 1 = 0 := hc2 2 1 (by decide) (by decide) (by decide)
    rw [Submodule.mem_bot]; ext r c; fin_cases r <;> fin_cases c <;>
      first | exact hc.1 | exact hc.2.1 | exact hc.2.2.trans h21 | exact h21 | exact hc2 _ _ (by decide) (by decide) (by decide)
  obtain ⟨U_J, b_J, W_J, v_J, G_op, T_rem, hJ12, hv_nz, hker3, hU_inj, hrel_Ac, hBe2,
    h_Trem_eq, h_Trem_rows, hG_vec⟩ := thm59_5_shared_bridge_w64 alg hl G hG9 G_part hGp_sub hGp_disj hGp_card
    aDir hU_vec hV_vec A_c hAc_A0 hAc_disj
  have hG_row0 : ∀ k A v r, aDir k r = 0 → (G_op k A v) r = 0 := fun k A v r hr => by
    obtain ⟨vec, hv⟩ := hG_vec k A v; rw [hv r, hr, zero_smul]
  have hA_col : ∀ A ∈ A_c, A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 2 1 = 0 := fun A hA => by
    induction hA using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> simp [E01, E10, E20]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => exact ⟨by simp [ih1.1, ih2.1], by simp [ih1.2.1, ih2.2.1], by simp [ih1.2.2, ih2.2.2]⟩
    | smul c _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2]⟩
  have hRow : ∀ A ∈ A_c, ∀ b₀ b₁ : Fin 3 → K,
      (T_rem A (rowsB3W64 b₀ b₁)) 0 = A 0 1 • b₁ - (G_op 0 A b₀) 0 ∧
      (T_rem A (rowsB3W64 b₀ b₁)) 1 = A 1 0 • b₀ - (G_op 1 A b₁) 1 ∧
      (T_rem A (rowsB3W64 b₀ b₁)) 2 = A 2 0 • b₀ - (G_op 2 A (b₀ + b₁)) 2 := fun A hA b₀ b₁ => by
    have ⟨hc0, hc1, hc2⟩ := hA_col A hA
    have hr := h_Trem_rows A b₀ b₁
    have hg01 : (G_op 0 A b₀) 1 = 0 := hG_row0 0 A b₀ 1 (by simp [aDir])
    have hg02 : (G_op 0 A b₀) 2 = 0 := hG_row0 0 A b₀ 2 (by simp [aDir])
    have hg10 : (G_op 1 A b₁) 0 = 0 := hG_row0 1 A b₁ 0 (by simp [aDir])
    have hg12 : (G_op 1 A b₁) 2 = 0 := hG_row0 1 A b₁ 2 (by simp [aDir])
    have hg20 : (G_op 2 A (b₀ + b₁)) 0 = 0 := hG_row0 2 A (b₀ + b₁) 0 (by simp [aDir])
    have hg21 : (G_op 2 A (b₀ + b₁)) 1 = 0 := hG_row0 2 A (b₀ + b₁) 1 (by simp [aDir])
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun hr 0
      change (T_rem A (rowsB3W64 b₀ b₁)) 0 = (A * rowsB3W64 b₀ b₁) 0 - ((G_op 0 A) b₀) 0 - ((G_op 1 A) b₁) 0 - ((G_op 2 A) (b₀ + b₁)) 0 at h0
      rw [row_of_mul_rowsB3_w64, hc0, hg10, hg20, zero_smul, zero_add, sub_zero, sub_zero] at h0; exact h0
    · have h1 := congrFun hr 1
      change (T_rem A (rowsB3W64 b₀ b₁)) 1 = (A * rowsB3W64 b₀ b₁) 1 - ((G_op 0 A) b₀) 1 - ((G_op 1 A) b₁) 1 - ((G_op 2 A) (b₀ + b₁)) 1 at h1
      rw [row_of_mul_rowsB3_w64, hc1, hg01, hg21, zero_smul, add_zero, sub_zero, sub_zero] at h1; exact h1
    · have h2 := congrFun hr 2
      change (T_rem A (rowsB3W64 b₀ b₁)) 2 = (A * rowsB3W64 b₀ b₁) 2 - ((G_op 0 A) b₀) 2 - ((G_op 1 A) b₁) 2 - ((G_op 2 A) (b₀ + b₁)) 2 at h2
      rw [row_of_mul_rowsB3_w64, hc2, hg02, hg12, zero_smul, add_zero, sub_zero, sub_zero] at h2; exact h2
  have mat_row0 : ∀ r : Fin 3, ((0 : Matrix (Fin 3) (Fin 3) K) r) = 0 := fun _ => rfl
  have h_P1 : ∀ A ∈ A_c, A ≠ 0 → ∀ w ≠ 0, ∃ b₀ b₁ : Fin 3 → K, T_rem A (rowsB3W64 b₀ b₁) *ᵥ w ≠ 0 := by
    intro A hA hAne w hw; by_contra! hkill
    have hkill_r : ∀ b₀ b₁ r, (T_rem A (rowsB3W64 b₀ b₁)) r ⬝ᵥ w = 0 := fun b₀ b₁ r => congrFun (hkill b₀ b₁) r
    have hA_nz : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 2 0 ≠ 0 := by
      by_contra! h0
      have ⟨hc0, hc1, hc2⟩ := hA_col A hA
      have hA2 : ∀ r : Fin 3, A r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A hA) r
      exact hAne (Matrix.ext fun r c => by fin_cases r <;> fin_cases c <;> simp [hc0, hc1, hc2, h0, hA2 0, hA2 1, hA2 2])
    rcases hA_nz with hx | hy | hz
    · obtain ⟨b₁, hb₁⟩ := exists_dotProduct_eq_one w hw
      have h0 := hkill_r 0 b₁ 0; rw [(hRow A hA 0 b₁).1, map_zero, mat_row0, sub_zero, smul_dotProduct, smul_eq_mul, hb₁, mul_one] at h0
      exact hx h0
    · obtain ⟨b₀, hb₀⟩ := exists_dotProduct_eq_one w hw
      have h1 := hkill_r b₀ 0 1; rw [(hRow A hA b₀ 0).2.1, map_zero, mat_row0, sub_zero, smul_dotProduct, smul_eq_mul, hb₀, mul_one] at h1
      exact hy h1
    · obtain ⟨b₀, hb₀⟩ := exists_dotProduct_eq_one w hw
      have h2 := hkill_r b₀ (-b₀) 2; rw [(hRow A hA b₀ (-b₀)).2.2, add_neg_cancel, map_zero, mat_row0, sub_zero, smul_dotProduct, smul_eq_mul, hb₀, mul_one] at h2
      exact hz h2
  have h_all3 : ∀ A ∈ A_c, A ≠ 0 →
      3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))) := by
    intro A hA hAne
    let S_A := Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))
    have hA_nz : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 2 0 ≠ 0 := by
      by_contra! h0; have ⟨hc0, hc1, hc2⟩ := hA_col A hA
      have hA2 : ∀ r : Fin 3, A r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A hA) r
      exact hAne (Matrix.ext fun r c => by fin_cases r <;> fin_cases c <;> simp [hc0, hc1, hc2, h0, hA2 0, hA2 1, hA2 2])
    rcases hA_nz with hx | hy | hz
    · exact span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 0 ((A 0 1)⁻¹ • u)))
        (fun u => Submodule.subset_span ⟨(0, (A 0 1)⁻¹ • u), rfl⟩) 0
        (fun u => by rw [(hRow A hA 0 _).1, map_zero, mat_row0, sub_zero, smul_smul, mul_inv_cancel₀ hx, one_smul])
    · exact span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 ((A 1 0)⁻¹ • u) 0))
        (fun u => Submodule.subset_span ⟨((A 1 0)⁻¹ • u, 0), rfl⟩) 1
        (fun u => by rw [(hRow A hA _ 0).2.1, map_zero, mat_row0, sub_zero, smul_smul, mul_inv_cancel₀ hy, one_smul])
    · exact span_surj_row_ge3_w64 S_A (fun u => T_rem A (rowsB3W64 ((A 2 0)⁻¹ • u) (-((A 2 0)⁻¹ • u))))
        (fun u => Submodule.subset_span ⟨((A 2 0)⁻¹ • u, -((A 2 0)⁻¹ • u)), rfl⟩) 2
        (fun u => by rw [(hRow A hA _ _).2.2, add_neg_cancel, map_zero, mat_row0, sub_zero, smul_smul, mul_inv_cancel₀ hz, one_smul])
  have h_dim3_contradict : ∀ (H_sub : Submodule K A_c) (S_H : Submodule K (Matrix (Fin 3) (Fin 3) K)),
      (∀ A ∈ H_sub, ∀ b₀ b₁, T_rem A.1 (rowsB3W64 b₀ b₁) ∈ S_H) → finrank K S_H ≤ 3 →
      E01 ∈ (H_sub.map A_c.subtype) →
      (∃ A₂ ∈ (H_sub.map A_c.subtype), A₂ 1 0 = 1 ∧ A₂ 0 1 = 0) →
      (∃ A₃ ∈ (H_sub.map A_c.subtype), A₃ 2 0 = 1 ∧ A₃ 0 1 = 0) → False := by
    intro H_sub S_H hSH hdim3 hE01 ⟨A₂, hA2, hA2_10, _⟩ ⟨A₃, hA3, hA3_20, _⟩
    have hE01_c : E01 ∈ A_c := Submodule.subset_span (by simp)
    have hA2_c : A₂ ∈ A_c := Submodule.map_subtype_le A_c H_sub hA2
    have hA3_c : A₃ ∈ A_c := Submodule.map_subtype_le A_c H_sub hA3
    have hE01_H : (⟨E01, hE01_c⟩ : A_c) ∈ H_sub := by
      rcases Submodule.mem_map.mp hE01 with ⟨x, hx, hxq⟩
      rw [show (⟨E01, hE01_c⟩ : A_c) = x from Subtype.ext hxq.symm]; exact hx
    have hA2_H : (⟨A₂, hA2_c⟩ : A_c) ∈ H_sub := by
      rcases Submodule.mem_map.mp hA2 with ⟨x, hx, hxq⟩
      rw [show (⟨A₂, hA2_c⟩ : A_c) = x from Subtype.ext hxq.symm]; exact hx
    have hA3_H : (⟨A₃, hA3_c⟩ : A_c) ∈ H_sub := by
      rcases Submodule.mem_map.mp hA3 with ⟨x, hx, hxq⟩
      rw [show (⟨A₃, hA3_c⟩ : A_c) = x from Subtype.ext hxq.symm]; exact hx
    have mat_row0 : ∀ r : Fin 3, ((0 : Matrix (Fin 3) (Fin 3) K) r) = 0 := fun _ => rfl
    obtain ⟨Φ, hΦ⟩ := span_col_basis_row_maps_w64 hdim3 (fun u => T_rem E01 (rowsB3W64 0 u))
      ⟨{ toFun := fun u => T_rem E01 (rowsB3W64 0 u),
         map_add' := fun u₁ u₂ => by
           have h := rowsB3_add_w64 (0 : Fin 3 → K) u₁ 0 u₂; rw [zero_add] at h
           change T_rem E01 (rowsB3W64 0 (u₁ + u₂)) = _; rw [h, map_add]
         map_smul' := fun c u => by
           have h := rowsB3_smul_w64 c (0 : Fin 3 → K) u; rw [smul_zero] at h
           change T_rem E01 (rowsB3W64 0 (c • u)) = _; rw [h, map_smul]; rfl },
       fun _ => rfl, fun u => hSH ⟨E01, hE01_c⟩ hE01_H 0 u⟩ 0
      (fun u => by rw [(hRow E01 hE01_c 0 u).1, map_zero, mat_row0, sub_zero]; simp [E01])
    have hΦ1_surj : Function.Surjective (Φ 1) := fun b₀ => by
      have hm := hΦ (T_rem A₂ (rowsB3W64 b₀ 0)) (hSH ⟨A₂, hA2_c⟩ hA2_H b₀ 0) 1
      rw [(hRow A₂ hA2_c b₀ 0).2.1, map_zero, mat_row0, sub_zero, hA2_10, one_smul] at hm
      exact ⟨_, hm.symm⟩
    have hΦ2_surj : Function.Surjective (Φ 2) := fun b₀ => by
      have hm := hΦ (T_rem A₃ (rowsB3W64 b₀ (-b₀))) (hSH ⟨A₃, hA3_c⟩ hA3_H b₀ (-b₀)) 2
      rw [(hRow A₃ hA3_c b₀ (-b₀)).2.2, add_neg_cancel, map_zero, mat_row0, sub_zero, hA3_20, one_smul] at hm
      exact ⟨_, hm.symm⟩
    have hΦ1_inj := LinearMap.injective_iff_surjective.mpr hΦ1_surj
    have hΦ2_inj := LinearMap.injective_iff_surjective.mpr hΦ2_surj
    have hG0_E01 : ∀ b₀ : Fin 3 → K, (G_op 0 E01 b₀) 0 = 0 := fun b₀ => by
      have hm := hΦ (T_rem E01 (rowsB3W64 b₀ 0)) (hSH ⟨E01, hE01_c⟩ hE01_H b₀ 0) 1
      have h1 : (T_rem E01 (rowsB3W64 b₀ 0)) 1 = 0 := by rw [(hRow E01 hE01_c b₀ 0).2.1, map_zero, mat_row0, sub_zero]; simp [E01]
      have h0 : (T_rem E01 (rowsB3W64 b₀ 0)) 0 = -(G_op 0 E01 b₀) 0 := by rw [(hRow E01 hE01_c b₀ 0).1]; simp [E01]
      rw [h1, h0] at hm; exact neg_eq_zero.mp (hΦ1_inj (hm.symm.trans (map_zero (Φ 1)).symm))
    have h2_0 : ∀ b₀ : Fin 3 → K, (0 : Fin 3 → K) = Φ 2 (-b₀) := fun b₀ => by
      have hm := hΦ (T_rem E01 (rowsB3W64 b₀ (-b₀))) (hSH ⟨E01, hE01_c⟩ hE01_H b₀ (-b₀)) 2
      have h2 : (T_rem E01 (rowsB3W64 b₀ (-b₀))) 2 = 0 := by
        rw [(hRow E01 hE01_c b₀ (-b₀)).2.2, add_neg_cancel, map_zero, mat_row0, sub_zero]; simp [E01]
      have h0 : (T_rem E01 (rowsB3W64 b₀ (-b₀))) 0 = -b₀ := by
        rw [(hRow E01 hE01_c b₀ (-b₀)).1, hG0_E01 b₀, sub_zero]; simp [E01]
      rw [h2, h0] at hm; exact hm
    have hne_s : (-Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) ≠ 0 := fun h => by
      have h0 := congrFun h 0; simp at h0
    exact hΦ2_inj.ne hne_s ((h2_0 (Pi.single 0 1)).symm.trans (map_zero (Φ 2)).symm)
  have h_P3 : 4 ≤ finrank K (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) =>
      T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))) := by
    by_contra! hle3
    exact h_dim3_contradict ⊤ (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) =>
      T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))) (fun A _ b₀ b₁ => Submodule.subset_span ⟨(A, b₀, b₁), rfl⟩)
      (Nat.lt_succ_iff.mp hle3)
      (by rw [Submodule.map_top, Submodule.range_subtype]; exact Submodule.subset_span (by simp))
      ⟨E10, by rw [Submodule.map_top, Submodule.range_subtype]; exact Submodule.subset_span (by simp), by simp [E10], by simp [E10]⟩
      ⟨E20, by rw [Submodule.map_top, Submodule.range_subtype]; exact Submodule.subset_span (by simp), by simp [E20], by simp [E20]⟩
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
    have hSH_mem : ∀ A ∈ H_sub, ∀ u₀ u₁, T_rem A.1 (rowsB3W64 u₀ u₁) ∈ S_H := fun A hA u₀ u₁ => by
      obtain ⟨c₁, B', hB', rfl⟩ := Submodule.mem_span_insert.mp hA
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hB'
      exact Submodule.subset_span ⟨((c₁, c₂), (u₀, u₁)), rfl⟩
    have hkill_H : ∀ A ∈ H_sub, T_rem A.1 (rowsB3W64 b₀ b₁) = 0 := fun A hA => by
      obtain ⟨c₁, B', hB', rfl⟩ := Submodule.mem_span_insert.mp hA
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hB'
      change T_rem (c₁ • A₁.1 + c₂ • A₂.1) (rowsB3W64 b₀ b₁) = 0
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hkill1, hkill2, smul_zero, smul_zero, add_zero]
    let piv_map : H_sub →ₗ[K] (Fin 2 → K) :=
      { toFun := fun A k => if k = 0 then A.1.1 0 1 else A.1.1 1 0
        map_add' := fun _ _ => by ext k; fin_cases k <;> simp,
        map_smul' := fun _ _ => by ext k; fin_cases k <;> simp }
    have hpiv_surj : Function.Surjective piv_map ∨ piv_map.ker ≠ ⊥ := by
      exact pivot_exit_w64 K H_sub piv_map hH2
    have h_type_xz : (∃ C₁ C₂ : H_sub, C₁.1.1 0 1 = 1 ∧ C₁.1.1 1 0 = 0 ∧ C₂.1.1 1 0 = 1 ∧ C₂.1.1 0 1 = 0) → False := by
      rintro ⟨C₁, C₂, hc1_01, hc1_10, hc2_10, hc2_01⟩
      have mat_row0 : ∀ r : Fin 3, ((0 : Matrix (Fin 3) (Fin 3) K) r) = 0 := fun _ => rfl
      obtain ⟨Φ, hΦ⟩ := span_col_basis_row_maps_w64 (Nat.lt_succ_iff.mp hle3) (fun u => T_rem C₁.1.1 (rowsB3W64 0 u))
        ⟨{ toFun := fun u => T_rem C₁.1.1 (rowsB3W64 0 u),
           map_add' := fun u₁ u₂ => by
             have h := rowsB3_add_w64 (0 : Fin 3 → K) u₁ 0 u₂; rw [zero_add] at h
             change T_rem C₁.1.1 (rowsB3W64 0 (u₁ + u₂)) = _; rw [h, map_add]
           map_smul' := fun c u => by
             have h := rowsB3_smul_w64 c (0 : Fin 3 → K) u; rw [smul_zero] at h
             change T_rem C₁.1.1 (rowsB3W64 0 (c • u)) = _; rw [h, map_smul]; rfl },
         fun _ => rfl, fun u => hSH_mem C₁.1 C₁.2 0 u⟩ 0
        (fun u => by rw [(hRow C₁.1.1 C₁.1.2 0 u).1, map_zero, mat_row0, sub_zero, hc1_01, one_smul])
      have hΦ1_surj : Function.Surjective (Φ 1) := fun u₀ => by
        have hm := hΦ (T_rem C₂.1.1 (rowsB3W64 u₀ 0)) (hSH_mem C₂.1 C₂.2 u₀ 0) 1
        rw [(hRow C₂.1.1 C₂.1.2 u₀ 0).2.1, map_zero, mat_row0, sub_zero, hc2_10, one_smul] at hm
        exact ⟨_, hm.symm⟩
      have hΦ1_inj := LinearMap.injective_iff_surjective.mpr hΦ1_surj
      have hb0_ne : b₀ ≠ 0 := fun hb0 => by
        have hk0 := congrFun (hkill_H C₁.1 C₁.2) 0
        change (T_rem C₁.1.1 (rowsB3W64 b₀ b₁)) 0 = 0 at hk0
        rw [(hRow C₁.1.1 C₁.1.2 b₀ b₁).1, hb0, map_zero, mat_row0, sub_zero, hc1_01, one_smul] at hk0
        rcases hbnz with h0 | h1; exact h0 hb0; exact h1 hk0
      have hk2_0 := congrFun (hkill_H C₂.1 C₂.2) 0
      change (T_rem C₂.1.1 (rowsB3W64 b₀ b₁)) 0 = 0 at hk2_0
      rw [(hRow C₂.1.1 C₂.1.2 b₀ b₁).1, hc2_01, zero_smul, zero_sub, neg_eq_zero] at hk2_0
      have hm := hΦ (T_rem C₂.1.1 (rowsB3W64 b₀ 0)) (hSH_mem C₂.1 C₂.2 b₀ 0) 1
      have hm0 : (T_rem C₂.1.1 (rowsB3W64 b₀ 0)) 0 = 0 := by rw [(hRow C₂.1.1 C₂.1.2 b₀ 0).1, hc2_01, zero_smul, zero_sub, hk2_0, neg_zero]
      have hm1 : (T_rem C₂.1.1 (rowsB3W64 b₀ 0)) 1 = b₀ := by rw [(hRow C₂.1.1 C₂.1.2 b₀ 0).2.1, map_zero, mat_row0, sub_zero, hc2_10, one_smul]
      rw [hm0, hm1, map_zero] at hm; exact hb0_ne hm
    rcases hpiv_surj with hsurj | hker_ne
    · obtain ⟨C₁, hC₁⟩ := hsurj ![1, 0]; obtain ⟨C₂, hC₂⟩ := hsurj ![0, 1]
      exact h_type_xz ⟨C₁, C₂, by simpa [piv_map] using congrFun hC₁ 0, by simpa [piv_map] using congrFun hC₁ 1,
        by simpa [piv_map] using congrFun hC₂ 1, by simpa [piv_map] using congrFun hC₂ 0⟩
    · obtain ⟨A_z, hAz_ker, hAz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hAz01 : A_z.1.1 0 1 = 0 := by simpa [piv_map] using congrFun (LinearMap.mem_ker.mp hAz_ker) 0
      have hAz10 : A_z.1.1 1 0 = 0 := by simpa [piv_map] using congrFun (LinearMap.mem_ker.mp hAz_ker) 1
      have hAz20 : A_z.1.1 2 0 ≠ 0 := fun h20 => hAz_ne (Subtype.ext (Subtype.ext (by
        have ⟨hc0, hc1, hc2⟩ := hA_col A_z.1.1 A_z.1.2
        have hA2 : ∀ r : Fin 3, A_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A_z.1.1 A_z.1.2) r
        ext r c; fin_cases r <;> fin_cases c <;> simp [hc0, hc1, hc2, hAz01, hAz10, h20, hA2 0, hA2 1, hA2 2])))
      let C_z : H_sub := (A_z.1.1 2 0)⁻¹ • A_z
      have hCz_20 : C_z.1.1 2 0 = 1 := by simp [C_z, inv_mul_cancel₀ hAz20]
      have hCz_01 : C_z.1.1 0 1 = 0 := by simp [C_z, hAz01]
      have hCz_10 : C_z.1.1 1 0 = 0 := by simp [C_z, hAz10]
      have hex_other : ∃ C₁ : H_sub, C₁.1.1 0 1 ≠ 0 ∨ C₁.1.1 1 0 ≠ 0 := by
        by_contra! h0
        have hle1 : H_sub ≤ Submodule.span K {C_z.1} := fun A hA => by
          have hA01 : A.1 0 1 = 0 := (h0 ⟨A, hA⟩).1; have hA10 : A.1 1 0 = 0 := (h0 ⟨A, hA⟩).2
          rw [Submodule.mem_span_singleton]; refine ⟨A.1 2 0, Subtype.ext ?_⟩
          have ⟨hc0, hc1, hc2⟩ := hA_col A.1 A.2; have ⟨hc0', hc1', hc2'⟩ := hA_col C_z.1.1 C_z.1.2
          have hA2 : ∀ r : Fin 3, A.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 A.1 A.2) r
          have hC2 : ∀ r : Fin 3, C_z.1.1 r 2 = 0 := fun r => by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun (hAc_A0 C_z.1.1 C_z.1.2) r
          ext r c; fin_cases r <;> fin_cases c <;>
            simp [hc0, hc1, hc2, hc0', hc1', hc2', hA2 0, hA2 1, hA2 2, hC2 0, hC2 1, hC2 2, hA01, hA10, hCz_20, hCz_01, hCz_10]
        have hd := (Submodule.finrank_mono hle1).trans (finrank_span_singleton (show C_z.1 ≠ 0 from fun h => by have := hCz_20; simp [h] at this)).le
        omega
      obtain ⟨C₁, hC₁_nz⟩ := hex_other
      rcases hC₁_nz with hC₁_01 | hC₁_10
      · have mat_row0 : ∀ r : Fin 3, ((0 : Matrix (Fin 3) (Fin 3) K) r) = 0 := fun _ => rfl
        let C₁' : H_sub := (C₁.1.1 0 1)⁻¹ • C₁
        have hC₁'_01 : C₁'.1.1 0 1 = 1 := by simp [C₁', inv_mul_cancel₀ hC₁_01]
        obtain ⟨Φ, hΦ⟩ := span_col_basis_row_maps_w64 (Nat.lt_succ_iff.mp hle3) (fun u => T_rem C₁'.1.1 (rowsB3W64 0 u))
          ⟨{ toFun := fun u => T_rem C₁'.1.1 (rowsB3W64 0 u),
             map_add' := fun u₁ u₂ => by
               have h := rowsB3_add_w64 (0 : Fin 3 → K) u₁ 0 u₂; rw [zero_add] at h
               change T_rem C₁'.1.1 (rowsB3W64 0 (u₁ + u₂)) = _; rw [h, map_add]
             map_smul' := fun c u => by
               have h := rowsB3_smul_w64 c (0 : Fin 3 → K) u; rw [smul_zero] at h
               change T_rem C₁'.1.1 (rowsB3W64 0 (c • u)) = _; rw [h, map_smul]; rfl },
           fun _ => rfl, fun u => hSH_mem C₁'.1 C₁'.2 0 u⟩ 0
          (fun u => by rw [(hRow C₁'.1.1 C₁'.1.2 0 u).1, map_zero, mat_row0, sub_zero, hC₁'_01, one_smul])
        have hΦ2_surj : Function.Surjective (Φ 2) := fun u₀ => by
          have hm := hΦ (T_rem C_z.1.1 (rowsB3W64 u₀ (-u₀))) (hSH_mem C_z.1 C_z.2 u₀ (-u₀)) 2
          rw [(hRow C_z.1.1 C_z.1.2 u₀ (-u₀)).2.2, add_neg_cancel, map_zero, mat_row0, sub_zero, hCz_20, one_smul] at hm
          exact ⟨_, hm.symm⟩
        have hb0_ne : b₀ ≠ 0 := fun hb0 => by
          have hk0 := congrFun (hkill_H C₁'.1 C₁'.2) 0
          change (T_rem C₁'.1.1 (rowsB3W64 b₀ b₁)) 0 = 0 at hk0
          rw [(hRow C₁'.1.1 C₁'.1.2 b₀ b₁).1, hb0, map_zero, mat_row0, sub_zero, hC₁'_01, one_smul] at hk0
          rcases hbnz with h0 | h1; exact h0 hb0; exact h1 hk0
        have hkz0 := congrFun (hkill_H C_z.1 C_z.2) 0
        change (T_rem C_z.1.1 (rowsB3W64 b₀ b₁)) 0 = 0 at hkz0
        rw [(hRow C_z.1.1 C_z.1.2 b₀ b₁).1, hCz_01, zero_smul, zero_sub, neg_eq_zero] at hkz0
        have hm := hΦ (T_rem C_z.1.1 (rowsB3W64 b₀ (-b₀))) (hSH_mem C_z.1 C_z.2 b₀ (-b₀)) 2
        have hm0 : (T_rem C_z.1.1 (rowsB3W64 b₀ (-b₀))) 0 = 0 := by rw [(hRow C_z.1.1 C_z.1.2 b₀ (-b₀)).1, hCz_01, zero_smul, zero_sub, hkz0, neg_zero]
        have hm2 : (T_rem C_z.1.1 (rowsB3W64 b₀ (-b₀))) 2 = b₀ := by rw [(hRow C_z.1.1 C_z.1.2 b₀ (-b₀)).2.2, add_neg_cancel, map_zero, mat_row0, sub_zero, hCz_20, one_smul]
        rw [hm0, hm2, map_zero] at hm; exact hb0_ne hm
      · have mat_row0 : ∀ r : Fin 3, ((0 : Matrix (Fin 3) (Fin 3) K) r) = 0 := fun _ => rfl
        let C₁' : H_sub := (C₁.1.1 1 0)⁻¹ • C₁
        have hC₁'_10 : C₁'.1.1 1 0 = 1 := by simp [C₁', inv_mul_cancel₀ hC₁_10]
        obtain ⟨Φ, hΦ⟩ := span_col_basis_row_maps_w64 (Nat.lt_succ_iff.mp hle3) (fun u => T_rem C₁'.1.1 (rowsB3W64 u 0))
          ⟨{ toFun := fun u => T_rem C₁'.1.1 (rowsB3W64 u 0),
             map_add' := fun u₁ u₂ => by
               have h := rowsB3_add_w64 u₁ 0 u₂ (0 : Fin 3 → K); rw [add_zero] at h
               change T_rem C₁'.1.1 (rowsB3W64 (u₁ + u₂) 0) = _; rw [h, map_add]
             map_smul' := fun c u => by
               have h := rowsB3_smul_w64 c u (0 : Fin 3 → K); rw [smul_zero] at h
               change T_rem C₁'.1.1 (rowsB3W64 (c • u) 0) = _; rw [h, map_smul]; rfl },
           fun _ => rfl, fun u => hSH_mem C₁'.1 C₁'.2 u 0⟩ 1
          (fun u => by rw [(hRow C₁'.1.1 C₁'.1.2 u 0).2.1, map_zero, mat_row0, sub_zero, hC₁'_10, one_smul])
        have hb1_ne : b₁ ≠ 0 := fun hb1 => by
          have hk1 := congrFun (hkill_H C₁'.1 C₁'.2) 1
          change (T_rem C₁'.1.1 (rowsB3W64 b₀ b₁)) 1 = 0 at hk1
          rw [(hRow C₁'.1.1 C₁'.1.2 b₀ b₁).2.1, hb1, map_zero, mat_row0, sub_zero, hC₁'_10, one_smul] at hk1
          rcases hbnz with h0 | h1; exact h0 hk1; exact h1 hb1
        have hkz1 := congrFun (hkill_H C_z.1 C_z.2) 1
        change (T_rem C_z.1.1 (rowsB3W64 b₀ b₁)) 1 = 0 at hkz1
        rw [(hRow C_z.1.1 C_z.1.2 b₀ b₁).2.1, hCz_10, zero_smul, zero_sub, neg_eq_zero] at hkz1
        have hm := hΦ (T_rem C_z.1.1 (rowsB3W64 (-b₁) b₁)) (hSH_mem C_z.1 C_z.2 (-b₁) b₁) 2
        have hm1 : (T_rem C_z.1.1 (rowsB3W64 (-b₁) b₁)) 1 = 0 := by rw [(hRow C_z.1.1 C_z.1.2 (-b₁) b₁).2.1, hCz_10, zero_smul, zero_sub, hkz1, neg_zero]
        have hm2 : (T_rem C_z.1.1 (rowsB3W64 (-b₁) b₁)) 2 = -b₁ := by rw [(hRow C_z.1.1 C_z.1.2 (-b₁) b₁).2.2, neg_add_cancel, map_zero, mat_row0, sub_zero, hCz_20, one_smul]
        rw [hm1, hm2, map_zero] at hm; exact hb1_ne (neg_eq_zero.mp hm)
  exact rref_trichotomy_close_w64 hJ12 A_c hAc3 U_J b_J W_J v_J hv_nz hker3 hU_inj hrel_Ac hBe2 T_rem h_Trem_eq h_P1
    (fun A hA hAne => (h_all3 A hA hAne).trans' (by decide))
    (fun A_b hAb_li =>
      have hne : ∀ p : Fin 3, (A_b p).1 ≠ 0 := fun p h0 => by
        have hAp0 : A_b p = 0 := Subtype.ext h0
        have hsum0 : (∑ x : Fin 3, (if x = p then (1 : K) else 0) • A_b x) = 0 := by
          rw [Finset.sum_eq_single p]
          · simp [hAp0]
          · intro q _ hqp; simp [hqp]
          · intro hm; exact False.elim (hm (Finset.mem_univ p))
        have hp0 := Fintype.linearIndependent_iff.mp hAb_li (fun x => if x = p then (1 : K) else 0) hsum0 p
        simp at hp0
      ⟨0, 1, by decide, h_all3 _ (A_b 0).2 (hne 0), h_all3 _ (A_b 1).2 (hne 1)⟩)
    h_P3 h_P4


end GroupABExclusionsW64
end MMRank.ExactAlgorithm
