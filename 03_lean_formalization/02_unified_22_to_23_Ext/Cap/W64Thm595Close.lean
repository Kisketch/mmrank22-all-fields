import Cap.W64Thm595GroupB

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section Thm595NormalFormAndDischarge

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private lemma unit_mulVec_single_w64 (M : (Matrix (Fin 3) (Fin 3) K)ˣ) (j : Fin 3) :
    (↑M : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single j (1 : K) =
      fun i => (↑M : Matrix (Fin 3) (Fin 3) K) i j := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma mul_vecMulVec_left_w64 (M : Matrix (Fin 3) (Fin 3) K) (x y : Fin 3 → K) :
    M * vecMulVec x y = vecMulVec (M *ᵥ x) y := by
  ext r c; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma vecMulVec_mul_transpose_w64 (w s : Fin 3 → K) (N : Matrix (Fin 3) (Fin 3) K) :
    vecMulVec w s * N.transpose = vecMulVec w (N *ᵥ s) := by
  ext r c; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma li_pair_of_distinct_lines_w64 {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hsp : Submodule.span K {u} ≠ Submodule.span K {v}) :
    LinearIndependent K ![u, v] := by
  rw [LinearIndependent.pair_iff]; intro a b hab
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add] at hab
    exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hv⟩
  · exfalso; apply hsp
    have hu_eq : u = (-a⁻¹ * b) • v := by
      have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
      calc u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (-(b • v)) := by rw [h1]
        _ = (-a⁻¹ * b) • v := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have hle : Submodule.span K {u} ≤ Submodule.span K {v} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr ⟨-a⁻¹ * b, hu_eq.symm⟩))
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hu, finrank_span_singleton hv])

private lemma three_cols_unit_w64 (c₀ c₁ c₂ : Fin 3 → K) (hli : LinearIndependent K ![c₀, c₁, c₂]) :
    ∃ M : (Matrix (Fin 3) (Fin 3) K)ˣ,
      (↑M : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 (1 : K) = c₀ ∧
      (↑M : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 1 (1 : K) = c₁ ∧
      (↑M : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 2 (1 : K) = c₂ := by
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => ![c₀, c₁, c₂] j i
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv' : ∑ j : Fin 3, v j • ![c₀, c₁, c₂] j = 0 := by
      rw [← show B *ᵥ v = ∑ j : Fin 3, v j • ![c₀, c₁, c₂] j from by ext i; simp [B, Matrix.mulVec, dotProduct, mul_comm]]
      exact LinearMap.mem_ker.mp hv
    ext j; exact Fintype.linearIndependent_iff.mp hli v hv' j
  let e := LinearEquiv.ofBijective B.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let M : (Matrix (Fin 3) (Fin 3) K)ˣ := ⟨B, e.symm.toLinearMap.toMatrix',
    Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact LinearMap.ext e.apply_symm_apply),
    Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact LinearMap.ext e.symm_apply_apply)⟩
  refine ⟨M, ?_, ?_, ?_⟩ <;> [rw [unit_mulVec_single_w64 M 0]; rw [unit_mulVec_single_w64 M 1]; rw [unit_mulVec_single_w64 M 2]] <;>
    ext i <;> rfl

private lemma s1_normalize_and_close_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hG9 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 9)
    (G_part : Fin 3 → Set I) (x_dir s_dir : Fin 3 → Fin 3 → K)
    (hGp_sub : ∀ k, G_part k ⊆ {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hGp_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (G_part k₁) (G_part k₂))
    (hGp_card : ∀ k, (G_part k).ncard = 3)
    (hx_in : ∀ k, x_dir k ≠ 0 ∧ x_dir k ∈ F)
    (hx_diff : ∀ k₁ k₂, k₁ ≠ k₂ → Submodule.span K {x_dir k₁} ≠ Submodule.span K {x_dir k₂})
    (hs_nz : ∀ k, s_dir k ≠ 0)
    (hUx : ∀ k, ∀ i ∈ G_part k, ∃ y : Fin 3 → K, alg.U i = vecMulVec (x_dir k) y)
    (hVs : ∀ k, ∀ i ∈ G_part k, ∃ w : Fin 3 → K, alg.V i = vecMulVec w (s_dir k))
    (M_Z : (Matrix (Fin 3) (Fin 3) K)ˣ) (aDir : Fin 3 → Fin 3 → K)
    (haDir_eq : ∀ k, ∃ c : K, c ≠ 0 ∧ (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ s_dir k = c • aDir k)
    (hclose : ∀ (alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (G' : Set I),
      G'.ncard = 9 → ∀ G_p' : Fin 3 → Set I, (∀ k, G_p' k ⊆ G') →
        Pairwise (fun k₁ k₂ => Disjoint (G_p' k₁) (G_p' k₂)) → (∀ k, (G_p' k).ncard = 3) →
        (∀ k, ∀ i ∈ G_p' k, ∃ y : Fin 3 → K,
          alg'.U i = vecMulVec (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k) y) →
        (∀ k, ∀ i ∈ G_p' k, ∃ w : Fin 3 → K, alg'.V i = vecMulVec w (aDir k)) → False) :
    False := by
  have hliX : LinearIndependent K ![x_dir 0, x_dir 1] :=
    li_pair_of_distinct_lines_w64 (hx_in 0).1 (hx_in 1).1 (hx_diff 0 1 (by decide))
  have hspF : Submodule.span K {x_dir 0, x_dir 1} = F := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨(hx_in 0).2, Set.singleton_subset_iff.mpr (hx_in 1).2⟩)) ?_
    rw [show ({x_dir 0, x_dir 1} : Set (Fin 3 → K)) = Set.range ![x_dir 0, x_dir 1] from by ext v; simp [Fin.exists_fin_two, or_comm],
      finrank_span_eq_card hliX, Fintype.card_fin, hF]
  have hx2_mem : x_dir 2 ∈ Submodule.span K {x_dir 0, x_dir 1} := hspF ▸ (hx_in 2).2
  obtain ⟨c₀, B', hB', hx2_eq⟩ := Submodule.mem_span_insert.mp hx2_mem
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hB'
  have hc₀ : c₀ ≠ 0 := fun h0 => by
    rw [h0, zero_smul, zero_add] at hx2_eq
    apply hx_diff 2 1 (by decide)
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr ⟨c₁, hx2_eq.symm⟩)))
      (by rw [finrank_span_singleton (hx_in 2).1, finrank_span_singleton (hx_in 1).1])
  have hc₁ : c₁ ≠ 0 := fun h1 => by
    rw [h1, zero_smul, add_zero] at hx2_eq
    apply hx_diff 2 0 (by decide)
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr ⟨c₀, hx2_eq.symm⟩)))
      (by rw [finrank_span_singleton (hx_in 2).1, finrank_span_singleton (hx_in 0).1])
  let x' : Fin 3 → (Fin 3 → K) := ![c₀ • x_dir 0, c₁ • x_dir 1, x_dir 2]
  have hx'_sum : x' 2 = x' 0 + x' 1 := hx2_eq
  have hliX' : LinearIndependent K ![x' 0, x' 1] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    have h01 := LinearIndependent.pair_iff.mp hliX (a * c₀) (b * c₁) (by
      simpa [x', smul_smul, mul_assoc] using hab)
    exact ⟨mul_eq_zero.mp h01.1 |>.resolve_right hc₀, mul_eq_zero.mp h01.2 |>.resolve_right hc₁⟩
  obtain ⟨M_X, hMX0, hMX1⟩ := exists_unit_cols_from_pair_w62 (x' 0) (x' 1) hliX'
  have hMX_e0 : (↑M_X : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 (1 : K) = x' 0 := by
    rw [unit_mulVec_single_w64]; exact hMX0
  have hMX_e1 : (↑M_X : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 1 (1 : K) = x' 1 := by
    rw [unit_mulVec_single_w64]; exact hMX1
  let PZ : (Matrix (Fin 3) (Fin 3) K)ˣ :=
    ⟨(↑M_Z : Matrix (Fin 3) (Fin 3) K).transpose, (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K).transpose,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  let alg' := tripleConjAlgW64 alg (M_X⁻¹) 1 PZ
  let F' : Submodule K (Fin 3 → K) := Submodule.span K {Pi.single 0 (1 : K), Pi.single 1 (1 : K)}
  let G' : Set I := {i : I | (alg'.U i).transpose ∈ matricesInto (S := Fin 3) F'}
  have hG_eq : G' = {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F} := by
    ext i; simp only [G', Set.mem_setOf_eq, mem_matricesInto, alg', tripleConjAlgW64, inv_one,
      Units.val_one, Matrix.mul_one]
    have hmul_vec : ∀ (N M : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K),
        (N * M).transpose.vecMulLinear v = N *ᵥ (M.transpose.vecMulLinear v) := fun N M v => by
      ext r; simp [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hmapF : ∀ u : Fin 3 → K, (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ u ∈ F' ↔ u ∈ F := fun u => by
      constructor
      · intro hu
        obtain ⟨a, B1, hB1, heq⟩ := Submodule.mem_span_insert.mp hu
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB1
        have hu_eq : u = a • x' 0 + b • x' 1 := by
          have := congrArg (fun v => (↑M_X : Matrix (Fin 3) (Fin 3) K) *ᵥ v) heq
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, hMX_e0, hMX_e1] at this
          exact this
        rw [hu_eq]
        exact F.add_mem (F.smul_mem a (F.smul_mem c₀ (hx_in 0).2)) (F.smul_mem b (F.smul_mem c₁ (hx_in 1).2))
      · intro hu; rw [← hspF] at hu
        obtain ⟨a, B1, hB1, rfl⟩ := Submodule.mem_span_insert.mp hu
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB1
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        have he0 : (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ x_dir 0 = c₀⁻¹ • Pi.single 0 (1 : K) := by
          have h := congrArg (fun v => (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX_e0
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h
          dsimp [x'] at h; rw [Matrix.mulVec_smul] at h
          have h' := congrArg (fun v => c₀⁻¹ • v) h
          rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul] at h'; exact h'.symm
        have he1 : (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ x_dir 1 = c₁⁻¹ • Pi.single 1 (1 : K) := by
          have h := congrArg (fun v => (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX_e1
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h
          dsimp [x'] at h; rw [Matrix.mulVec_smul] at h
          have h' := congrArg (fun v => c₁⁻¹ • v) h
          rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul] at h'; exact h'.symm
        rw [he0, he1, smul_smul, smul_smul]
        exact F'.add_mem (F'.smul_mem _ (Submodule.subset_span (by simp)))
          (F'.smul_mem _ (Submodule.subset_span (by simp)))
    constructor
    · rintro h _ ⟨v, rfl⟩
      have hv1 : ((↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.U i).transpose.vecMulLinear v ∈ F' := h ⟨v, rfl⟩
      rw [hmul_vec] at hv1
      exact (hmapF _).mp hv1
    · rintro h _ ⟨v, rfl⟩
      rw [hmul_vec]
      exact (hmapF _).mpr (h ⟨v, rfl⟩)
  have hU' : ∀ k, ∀ i ∈ G_part k, ∃ y : Fin 3 → K,
      alg'.U i = vecMulVec (![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k) y := fun k i hi => by
    obtain ⟨y, hy⟩ := hUx k i hi
    have hMX_inv : (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ x' k =
        ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] k := by
      fin_cases k
      · have h := congrArg (fun v => (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX_e0
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; exact h.symm
      · have h := congrArg (fun v => (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX_e1
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; exact h.symm
      · change (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ (x' 2) = _
        rw [hx'_sum, Matrix.mulVec_add]
        have h0 := congrArg (fun v => (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX_e0
        have h1 := congrArg (fun v => (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMX_e1
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h0 h1
        rw [← h0, ← h1]; rfl
    let y' : Fin 3 → K := match k with | 0 => c₀⁻¹ • y | 1 => c₁⁻¹ • y | 2 => y
    have hUeq : alg.U i = vecMulVec (x' k) y' := by
      rw [hy]; fin_cases k
      · ext r c
        change x_dir 0 r * y c = (c₀ * x_dir 0 r) * (c₀⁻¹ * y c)
        calc x_dir 0 r * y c = (c₀ * c₀⁻¹) * (x_dir 0 r * y c) := by rw [mul_inv_cancel₀ hc₀, one_mul]
          _ = (c₀ * x_dir 0 r) * (c₀⁻¹ * y c) := by ring
      · ext r c
        change x_dir 1 r * y c = (c₁ * x_dir 1 r) * (c₁⁻¹ * y c)
        calc x_dir 1 r * y c = (c₁ * c₁⁻¹) * (x_dir 1 r * y c) := by rw [mul_inv_cancel₀ hc₁, one_mul]
          _ = (c₁ * x_dir 1 r) * (c₁⁻¹ * y c) := by ring
      · rfl
    refine ⟨y', ?_⟩
    change (↑(M_X⁻¹) : Matrix (Fin 3) (Fin 3) K) * alg.U i * 1 = _
    rw [Matrix.mul_one, hUeq, mul_vecMulVec_left_w64, hMX_inv]
  have hV' : ∀ k, ∀ i ∈ G_part k, ∃ w : Fin 3 → K, alg'.V i = vecMulVec w (aDir k) := fun k i hi => by
    obtain ⟨w, hw⟩ := hVs k i hi; obtain ⟨c, _, hc⟩ := haDir_eq k
    refine ⟨c • w, ?_⟩
    change 1 * alg.V i * (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K) = _
    rw [Matrix.one_mul, show (↑(PZ⁻¹) : Matrix (Fin 3) (Fin 3) K) = (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K).transpose from rfl,
      hw, vecMulVec_mul_transpose_w64, hc]
    ext r c'; simp [vecMulVec, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
  exact hclose alg' G' (hG_eq ▸ hG9) G_part (fun k => hG_eq ▸ hGp_sub k) hGp_disj hGp_card hU' hV'

/-- Over **arbitrary `[Field K]`** (`char K = 2` included), excludes `W63`'s `h_thm59_5`
    `3`-distinct-line `3`-atom `9`-label `h = 3` leaf. -/
theorem nine_plane_h3_thm59_5_contradiction
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (hG9 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 9)
    (G_part : Fin 3 → Set I) (C_atom : Fin 3 → Matrix (Fin 3) (Fin 3) K) (x_dir : Fin 3 → Fin 3 → K)
    (hGp_sub : ∀ k, G_part k ⊆ {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hGp_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (G_part k₁) (G_part k₂))
    (hGp_card : ∀ k, (G_part k).ncard = 3)
    (_hCk_T : ∀ k, C_atom k ∈ alg.toCoefficients.supportedTests {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F})
    (hC_li : LinearIndependent K C_atom)
    (hCk_supp : ∀ k, {i | alg.toCoefficients.gamma (C_atom k) i ≠ 0} = G_part k)
    (hAtom : ∀ k, alg.ThreeTermPhysicalAtom (C_atom k))
    (hx_in : ∀ k, x_dir k ≠ 0 ∧ x_dir k ∈ F)
    (hx_diff : ∀ k₁ k₂, k₁ ≠ k₂ → Submodule.span K {x_dir k₁} ≠ Submodule.span K {x_dir k₂})
    (hUx : ∀ k, ∀ i ∈ G_part k, ∃ y : Fin 3 → K, alg.U i = vecMulVec (x_dir k) y) :
    False := by
  choose p_dir s_dir hp_nz hs_nz hps_eq hUp_sp hVs_sp _ _ using hAtom
  have hp_in_F : ∀ k, p_dir k ∈ F := fun k => by
    have hsp_le : fixedColumnSpace (Q := Fin 3) (p_dir k) ≤ fixedColumnSpace (Q := Fin 3) (x_dir k) := by
      rw [← hUp_sp k, Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
      rw [hCk_supp k] at hi; obtain ⟨y, hy⟩ := hUx k i hi; exact ⟨y, hy.symm⟩
    have hC_in : C_atom k ∈ fixedColumnSpace (Q := Fin 3) (x_dir k) := by
      apply hsp_le; rw [← hps_eq k]; exact ⟨s_dir k, rfl⟩
    obtain ⟨y, hy⟩ := hC_in
    change vecMulVec (x_dir k) y = C_atom k at hy
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (hs_nz k)
    have hcol := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => fun r => M r c₀) (hy.trans (hps_eq k).symm)
    have hp_eq : p_dir k = ((s_dir k c₀)⁻¹ * y c₀) • x_dir k := by
      ext r; have hr := congrFun hcol r
      change x_dir k r * y c₀ = p_dir k r * s_dir k c₀ at hr
      calc p_dir k r = (p_dir k r * s_dir k c₀) * (s_dir k c₀)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc₀, mul_one]
        _ = (x_dir k r * y c₀) * (s_dir k c₀)⁻¹ := by rw [← hr]
        _ = (((s_dir k c₀)⁻¹ * y c₀) • x_dir k) r := by simp [smul_eq_mul]; ring
    rw [hp_eq]; exact F.smul_mem _ (hx_in k).2
  let S_s : Submodule K (Fin 3 → K) := Submodule.span K (Set.range s_dir)
  have hSs_ge2 : 2 ≤ finrank K S_s := by
    by_contra! hle1
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin 3 → K, ∀ k, s_dir k ∈ Submodule.span K {s₀} := by
      by_cases hb : S_s = ⊥
      · refine ⟨0, fun k => by
          have hm : s_dir k ∈ S_s := Submodule.subset_span ⟨k, rfl⟩
          rw [hb, Submodule.mem_bot] at hm; simp [hm]⟩
      · obtain ⟨s₀, hs₀_m, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
        have hsp : S_s = Submodule.span K {s₀} :=
          eq_span_singleton_of_mem_of_finrank_eq_one (by have := Submodule.finrank_eq_zero.not.mpr hb; omega) hs₀_m hs₀_ne
        exact ⟨s₀, fun k => hsp ▸ Submodule.subset_span ⟨k, rfl⟩⟩
    let rowMap : F →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
      { toFun := fun p => vecMulVec p.1 s₀
        map_add' := fun p₁ p₂ => by ext r c; simp [vecMulVec, add_mul]
        map_smul' := fun r p => by ext a c; simp [vecMulVec, smul_eq_mul, mul_assoc] }
    have hC_in_rng : ∀ k, C_atom k ∈ rowMap.range := fun k => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hs₀ k)
      refine ⟨⟨c • p_dir k, F.smul_mem c (hp_in_F k)⟩, ?_⟩
      change vecMulVec (c • p_dir k) s₀ = C_atom k
      rw [← hps_eq k, ← hc]; ext r c'; simp [vecMulVec, mul_assoc, mul_left_comm, mul_comm]
    have hle : Submodule.span K (Set.range C_atom) ≤ rowMap.range :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hC_in_rng k)
    have hd := (Submodule.finrank_mono hle).trans rowMap.finrank_range_le
    rw [finrank_span_eq_card hC_li, Fintype.card_fin, hF] at hd; omega
  have hVs_orig : ∀ k, ∀ i ∈ G_part k, ∃ w : Fin 3 → K, alg.V i = vecMulVec w (s_dir k) := fun k i hi => by
    have hm : (alg.V i).transpose ∈ fixedColumnSpace (Q := Fin 3) (s_dir k) := by
      rw [← hVs_sp k]; exact Submodule.subset_span ⟨i, (hCk_supp k).symm ▸ hi, rfl⟩
    obtain ⟨w, hw⟩ := hm
    change vecMulVec (s_dir k) w = (alg.V i).transpose at hw
    exact ⟨w, by rw [← Matrix.transpose_transpose (alg.V i), ← hw, transpose_vecMulVec]⟩
  have hSs_le3 : finrank K S_s ≤ 3 := (Submodule.finrank_le S_s).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  by_cases hSs3 : finrank K S_s = 3
  · have hs_li : LinearIndependent K s_dir :=
      linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact hSs3.symm)
    obtain ⟨M_Z, hMZ0, hMZ1, hMZ2⟩ := three_cols_unit_w64 (s_dir 0) (s_dir 1) (s_dir 2)
      (by convert hs_li; ext k; fin_cases k <;> rfl)
    exact s1_normalize_and_close_w64 alg hl F hF hG9 G_part x_dir s_dir hGp_sub hGp_disj hGp_card hx_in hx_diff hs_nz
      hUx hVs_orig M_Z ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
      (fun k => ⟨1, one_ne_zero, by
        rw [one_smul]; fin_cases k
        · have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZ0
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; exact h.symm
        · have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZ1
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; exact h.symm
        · have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZ2
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; exact h.symm⟩)
      (fun alg' G' hG9' G_p' hsub' hdisj' hcard' hU' hV' =>
        thm59_5_group_a_exclusion_w64 alg' hl G' hG9' G_p' hsub' hdisj' hcard' hU' hV')
  · have hSs2 : finrank K S_s = 2 := by omega
    by_cases hpw : Pairwise (fun k₁ k₂ => Submodule.span K {s_dir k₁} ≠ Submodule.span K {s_dir k₂})
    · have hs01_li : LinearIndependent K ![s_dir 0, s_dir 1] :=
        li_pair_of_distinct_lines_w64 (hs_nz 0) (hs_nz 1) (hpw (by decide))
      have hspS : Submodule.span K {s_dir 0, s_dir 1} = S_s := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨Submodule.subset_span ⟨0, rfl⟩,
            Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨1, rfl⟩)⟩)) ?_
        rw [show ({s_dir 0, s_dir 1} : Set (Fin 3 → K)) = Set.range ![s_dir 0, s_dir 1] from by ext v; simp [Fin.exists_fin_two, or_comm],
          finrank_span_eq_card hs01_li, Fintype.card_fin, hSs2]
      have hs2_mem : s_dir 2 ∈ Submodule.span K {s_dir 0, s_dir 1} := by
        rw [hspS]; exact Submodule.subset_span ⟨2, rfl⟩
      obtain ⟨d₀, B', hB', hs2_eq⟩ := Submodule.mem_span_insert.mp hs2_mem
      obtain ⟨d₁, rfl⟩ := Submodule.mem_span_singleton.mp hB'
      have hd₀ : d₀ ≠ 0 := fun h0 => hpw (by decide : (2 : Fin 3) ≠ 1) (by
        rw [h0, zero_smul, zero_add] at hs2_eq
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr ⟨d₁, hs2_eq.symm⟩)))
          (by rw [finrank_span_singleton (hs_nz 2), finrank_span_singleton (hs_nz 1)]))
      have hd₁ : d₁ ≠ 0 := fun h1 => hpw (by decide : (2 : Fin 3) ≠ 0) (by
        rw [h1, zero_smul, add_zero] at hs2_eq
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton.mpr ⟨d₀, hs2_eq.symm⟩)))
          (by rw [finrank_span_singleton (hs_nz 2), finrank_span_singleton (hs_nz 0)]))
      have hs'_li : LinearIndependent K ![d₀ • s_dir 0, d₁ • s_dir 1] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have h01 := LinearIndependent.pair_iff.mp hs01_li (a * d₀) (b * d₁) (by simpa [smul_smul, mul_assoc] using hab)
        exact ⟨mul_eq_zero.mp h01.1 |>.resolve_right hd₀, mul_eq_zero.mp h01.2 |>.resolve_right hd₁⟩
      obtain ⟨M_Z, hMZ0, hMZ1⟩ := exists_unit_cols_from_pair_w62 (d₀ • s_dir 0) (d₁ • s_dir 1) hs'_li
      have hMZe0 : (↑M_Z : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 (1 : K) = d₀ • s_dir 0 := by rw [unit_mulVec_single_w64]; exact hMZ0
      have hMZe1 : (↑M_Z : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 1 (1 : K) = d₁ • s_dir 1 := by rw [unit_mulVec_single_w64]; exact hMZ1
      exact s1_normalize_and_close_w64 alg hl F hF hG9 G_part x_dir s_dir hGp_sub hGp_disj hGp_card hx_in hx_diff hs_nz
        hUx hVs_orig M_Z ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1]
        (fun k => by
          fin_cases k
          · refine ⟨d₀⁻¹, inv_ne_zero hd₀, ?_⟩
            have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe0
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
            have h' := congrArg (fun v => d₀⁻¹ • v) h
            rw [smul_smul, inv_mul_cancel₀ hd₀, one_smul] at h'; exact h'.symm
          · refine ⟨d₁⁻¹, inv_ne_zero hd₁, ?_⟩
            have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe1
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul] at h
            have h' := congrArg (fun v => d₁⁻¹ • v) h
            rw [smul_smul, inv_mul_cancel₀ hd₁, one_smul] at h'; exact h'.symm
          · refine ⟨1, one_ne_zero, ?_⟩
            have h0 := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe0
            have h1 := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe1
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h0 h1
            change (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ s_dir 2 =
              (1 : K) • ![Pi.single 0 1, Pi.single 1 1, Pi.single 0 1 + Pi.single 1 1] 2
            rw [one_smul, hs2_eq, Matrix.mulVec_add, ← h0, ← h1]; rfl)
        (fun alg' G' hG9' G_p' hsub' hdisj' hcard' hU' hV' =>
          thm59_5_group_b_3c_exclusion_w64 alg' hl G' hG9' G_p' hsub' hdisj' hcard' hU' hV')
    · simp only [Pairwise, not_forall, not_not] at hpw
      obtain ⟨k₁, k₂, hk12, hsp12⟩ := hpw
      obtain ⟨k₃, hk13, hk23⟩ : ∃ k₃ : Fin 3, k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | contradiction | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k₁ * Equiv.swap 1 (Equiv.swap 0 k₁ k₂)
      have hσ_012 : ∃ k₀' k₁' k₂' : Fin 3, k₀' ≠ k₁' ∧ k₀' ≠ k₂' ∧ k₁' ≠ k₂' ∧
          Submodule.span K {s_dir k₀'} = Submodule.span K {s_dir k₁'} := ⟨k₁, k₂, k₃, hk12, hk13, hk23, hsp12⟩
      obtain ⟨σp, hσ0, hσ1, hσ2⟩ : ∃ σp : Equiv.Perm (Fin 3), σp 0 = k₁ ∧ σp 1 = k₂ ∧ σp 2 = k₃ := by
        let f : Fin 3 → Fin 3 := ![k₁, k₂, k₃]
        have hf_inj : Function.Injective f := fun a b hab => by
          dsimp [f] at hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
          all_goals first
            | exact False.elim (hk12 hab)
            | exact False.elim (hk13 hab)
            | exact False.elim (hk12 hab.symm)
            | exact False.elim (hk23 hab)
            | exact False.elim (hk13 hab.symm)
            | exact False.elim (hk23 hab.symm)
        exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩), rfl, rfl, rfl⟩
      have h02_diff : Submodule.span K {s_dir (σp 0)} ≠ Submodule.span K {s_dir (σp 2)} := fun hsp02 => by
        have hsub : S_s ≤ Submodule.span K {s_dir (σp 0)} := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          rcases (show k = σp 0 ∨ k = σp 1 ∨ k = σp 2 from by
            have := Equiv.surjective σp k; obtain ⟨m, hm⟩ := this
            fin_cases m <;> [left; (right; left); (right; right)] <;> exact hm.symm) with rfl | rfl | rfl
          · exact Submodule.subset_span (Set.mem_singleton _)
          · rw [hσ0, hσ1, hsp12]; exact Submodule.subset_span (Set.mem_singleton _)
          · rw [hsp02]; exact Submodule.subset_span (Set.mem_singleton _)
        have hd := (Submodule.finrank_mono hsub).trans (finrank_span_singleton (hs_nz (σp 0))).le; omega
      have hs02_li : LinearIndependent K ![s_dir (σp 0), s_dir (σp 2)] :=
        li_pair_of_distinct_lines_w64 (hs_nz (σp 0)) (hs_nz (σp 2)) h02_diff
      obtain ⟨M_Z, hMZ0, hMZ1⟩ := exists_unit_cols_from_pair_w62 (s_dir (σp 0)) (s_dir (σp 2)) hs02_li
      have hMZe0 : (↑M_Z : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 (1 : K) = s_dir (σp 0) := by rw [unit_mulVec_single_w64]; exact hMZ0
      have hMZe1 : (↑M_Z : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 1 (1 : K) = s_dir (σp 2) := by rw [unit_mulVec_single_w64]; exact hMZ1
      have hs1_sc : ∃ c : K, c ≠ 0 ∧ s_dir (σp 1) = c • s_dir (σp 0) := by
        have hm : s_dir (σp 1) ∈ Submodule.span K {s_dir (σp 0)} := by
          rw [hσ0, hσ1, hsp12]; exact Submodule.subset_span (Set.mem_singleton _)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
        exact ⟨c, fun h0 => hs_nz (σp 1) (by rw [← hc, h0, zero_smul]), hc.symm⟩
      obtain ⟨c, hc_nz, hc_eq⟩ := hs1_sc
      exact s1_normalize_and_close_w64 alg hl F hF hG9 (fun k => G_part (σp k)) (fun k => x_dir (σp k))
        (fun k => s_dir (σp k)) (fun k => hGp_sub (σp k))
        (fun k₁ k₂ hne => hGp_disj (σp k₁) (σp k₂) (fun heq => hne (σp.injective heq)))
        (fun k => hGp_card (σp k)) (fun k => hx_in (σp k))
        (fun k₁ k₂ hne => hx_diff (σp k₁) (σp k₂) (fun heq => hne (σp.injective heq)))
        (fun k => hs_nz (σp k)) (fun k => hUx (σp k)) (fun k => hVs_orig (σp k))
        M_Z ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]
        (fun k => by
          fin_cases k
          · refine ⟨1, one_ne_zero, ?_⟩
            have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe0
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; simpa using h.symm
          · refine ⟨c, hc_nz, ?_⟩
            have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe0
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h
            change (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ s_dir (σp 1) =
              c • ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1] 1
            rw [hc_eq, Matrix.mulVec_smul, ← h]; rfl
          · refine ⟨1, one_ne_zero, ?_⟩
            have h := congrArg (fun v => (↑(M_Z⁻¹) : Matrix (Fin 3) (Fin 3) K) *ᵥ v) hMZe1
            rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h; simpa using h.symm)
        (fun alg' G' hG9' G_p' hsub' hdisj' hcard' hU' hV' =>
          thm59_5_group_b_2c_exclusion_w64 alg' hl G' hG9' G_p' hsub' hdisj' hcard' hU' hV')

end Thm595NormalFormAndDischarge

end MMRank.ExactAlgorithm
