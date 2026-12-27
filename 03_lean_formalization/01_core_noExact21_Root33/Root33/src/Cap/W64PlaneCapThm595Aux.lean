import Cap.W63PlaneCapNineH3AndEightFullClosure

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators
universe uK
section PivotAndU3AuxW64
variable {K : Type uK} [Field K]

/-- `Lemma 58.1` (`r21_round58_440_coplanar_and_collinear.md`, arbitrary `[Field K]`):
    for any finite nonzero vectors `v : J → (Fin 3 → K)` and subspace `S ≤ (J → K)`,
    `C_S := {c | ∀ b, (fun t => c t * (v t ⬝ᵥ b)) ∈ S}` satisfies `finrank K C_S ≤ finrank K S`. -/
lemma rref_pivot_dim_le_w64 {J : Type*} [Fintype J]
    (v : J → (Fin 3 → K)) (hv : ∀ t, v t ≠ 0) (S : Submodule K (J → K))
    (C_S : Submodule K (J → K)) (hC_sub : ∀ c ∈ C_S, ∀ b : Fin 3 → K, (fun t => c t * (v t ⬝ᵥ b)) ∈ S) :
    finrank K C_S ≤ finrank K S := by
  have hrec : ∀ d : ℕ, ∀ V : Submodule K (J → K), V ≤ C_S → finrank K V = d →
      ∃ w : Fin d → S, LinearIndependent K w ∧
        ∀ p : Fin d, ∃ c ∈ V, ∃ b : Fin 3 → K, (w p).1 = fun t => c t * (v t ⬝ᵥ b) := by
    intro d; induction d with
    | zero => intro _ _ _; exact ⟨Fin.elim0, linearIndependent_empty_type, fun p => Fin.elim0 p⟩
    | succ d ih =>
      intro V hVC hd
      have hne : V ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd; omega
      obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : J, c₀ i₀ ≠ 0 := by by_contra! h0; exact hc₀_ne (funext h0)
      let ev : V →ₗ[K] K := { toFun := fun c => c.1 i₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hev_surj : Function.Surjective ev := fun r =>
        ⟨(r * (c₀ i₀)⁻¹) • ⟨c₀, hc₀_mem⟩, by change (r * (c₀ i₀)⁻¹) * c₀ i₀ = r; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]⟩
      have hev_dim := ev.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, finrank_self, hd] at hev_dim
      let V' : Submodule K (J → K) := ev.ker.map V.subtype
      obtain ⟨w', hw'_li, hw'_src⟩ := ih V' ((Submodule.map_subtype_le V ev.ker).trans hVC) (by rw [V.finrank_map_subtype_eq ev.ker]; omega)
      obtain ⟨b₀, hb₀⟩ := exists_dotProduct_eq_one (v i₀) (hv i₀)
      have hb₀' : v i₀ ⬝ᵥ b₀ = 1 := by rw [dotProduct_comm]; exact hb₀
      let w₀ : S := ⟨fun t => c₀ t * (v t ⬝ᵥ b₀), hC_sub c₀ (hVC hc₀_mem) b₀⟩
      have hw'_zero_i0 : ∀ p : Fin d, (w' p).1 i₀ = 0 := fun p => by
        obtain ⟨c, hcV', b, hwe⟩ := hw'_src p; obtain ⟨⟨c', _⟩, hc'ker, rfl⟩ := hcV'
        have hci0 : c' i₀ = 0 := hc'ker; rw [hwe]; simp [hci0]
      have hw0_nz : w₀.1 i₀ ≠ 0 := by simp [w₀, hb₀', hi₀]
      refine ⟨Fin.cons w₀ w', ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]; intro f hf
        have h0_coord : f 0 * w₀.1 i₀ + ∑ p : Fin d, f p.succ * (w' p).1 i₀ = 0 := by
          simpa [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using congrArg (fun x : S => x.1 i₀) hf
        have htail0 : (∑ p : Fin d, f p.succ * (w' p).1 i₀) = 0 := Finset.sum_eq_zero fun p _ => by rw [hw'_zero_i0 p, mul_zero]
        rw [htail0, add_zero] at h0_coord
        have hf0 : f 0 = 0 := (mul_eq_zero.mp h0_coord).resolve_right hw0_nz
        rw [Fin.sum_univ_succ, Fin.cons_zero, hf0, zero_smul, zero_add] at hf
        exact Fin.cases hf0 (Fintype.linearIndependent_iff.mp hw'_li (fun p => f p.succ) (by simpa [Fin.cons_succ] using hf))
      · intro k; refine Fin.cases ⟨c₀, hc₀_mem, b₀, rfl⟩ (fun p => ?_) k
        obtain ⟨c, hcV', b, hwe⟩ := hw'_src p; exact ⟨c, Submodule.map_subtype_le V ev.ker hcV', b, hwe⟩
  obtain ⟨w, hw_li, _⟩ := hrec (finrank K C_S) C_S le_rfl rfl
  simpa using hw_li.fintype_card_le_finrank

/-- Linear row-eval map `Φ : (Fin 3 → A') →ₗ[K] (Fin M → K)`. -/
def u3RowEvalMapW64 (A' : Submodule K (Matrix (Fin 3) (Fin 3) K)) {M : ℕ}
    (a : Fin M → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (q : Fin M → (Fin 3 → K)) :
    (Fin 3 → A') →ₗ[K] (Fin M → K) where
  toFun A_tup m := ∑ j : Fin 3, a m (A_tup j).1 * q m j
  map_add' _ _ := by ext m; simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext m; simp [map_smul, smul_eq_mul, Finset.mul_sum]; congr 1; ext j; ring

lemma u3_eval_identity_w64 (A' B_sub : Submodule K (Matrix (Fin 3) (Fin 3) K)) {M : ℕ}
    (a b : Fin M → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (p q : Fin M → (Fin 3 → K))
    (hform : ∀ A ∈ A', ∀ B ∈ B_sub,
      A * B = ∑ m : Fin M, (a m A * b m B) • vecMulVec (p m) (q m))
    (A_tup : Fin 3 → A') {B : Matrix (Fin 3) (Fin 3) K} (hB : B ∈ B_sub) :
    (fun r : Fin 3 => ∑ j : Fin 3, ((A_tup j).1 * B) r j) =
      ∑ m : Fin M, (b m B * u3RowEvalMapW64 A' a q A_tup m) • p m := by
  ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin 3, ((A_tup j).1 * B) r j = ∑ m : Fin M, (a m (A_tup j).1 * b m B) * (p m r * q m j) := fun j => by
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Matrix.of_apply] using
      congrFun (congrFun (hform (A_tup j).1 (A_tup j).2 B hB) r) j
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
  simp only [u3RowEvalMapW64, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring

/-- `Lemma 58.2` (arbitrary `[Field K]`): `u3RowEvalMapW64` is injective and `3 * finrank K A' ≤ M`. -/
lemma u3_rank_bound_from_bilinear_w64 (A' B_sub : Submodule K (Matrix (Fin 3) (Fin 3) K)) {M : ℕ}
    (a b : Fin M → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (p q : Fin M → (Fin 3 → K))
    (hB_cov : ∀ k j₀ : Fin 3, (∀ A ∈ A', A *ᵥ Pi.single k 1 = 0) ∨ Matrix.single k j₀ 1 ∈ B_sub)
    (hform : ∀ A ∈ A', ∀ B ∈ B_sub, A * B = ∑ m : Fin M, (a m A * b m B) • vecMulVec (p m) (q m)) :
    Function.Injective (u3RowEvalMapW64 A' a q) ∧ 3 * finrank K A' ≤ M := by
  have hinj : Function.Injective (u3RowEvalMapW64 A' a q) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro A_tup hker; rw [LinearMap.mem_ker] at hker
    funext j₀; apply Subtype.ext; ext r k; rcases hB_cov k j₀ with hkill | hmem
    · simpa [Matrix.mulVec_single, Pi.single_apply] using congrFun (hkill (A_tup j₀).1 (A_tup j₀).2) r
    · have hid := congrFun (u3_eval_identity_w64 A' B_sub a b p q hform A_tup hmem) r
      rw [show (∑ m : Fin M, (b m (Matrix.single k j₀ 1) * u3RowEvalMapW64 A' a q A_tup m) • p m) r = 0 by simp [hker]] at hid
      have hlhs : (∑ j : Fin 3, ((A_tup j).1 * Matrix.single k j₀ (1 : K)) r j) = (A_tup j₀).1 r k := by
        rw [Finset.sum_eq_single j₀]
        · rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hm; exact False.elim (hm (Finset.mem_univ k))
        · intro j _ hj; simp only [Matrix.mul_apply, Matrix.single_apply]; exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hj]
        · intro hm; exact False.elim (hm (Finset.mem_univ j₀))
      simpa [← hlhs] using hid
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  exact ⟨hinj, hle⟩

/-- Embeds `u * w^T` (`u : Fin 3 → K`, `w : Fin 2 → K`) into the first 2 columns of `Mat₃(K)`. -/
def matTwoColsW64 (u : Fin 3 → K) (w : Fin 2 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of (fun r c => if h : c.1 < 2 then u r * w ⟨c.1, h⟩ else 0)

/-- Embeds `[w₀, w₁, 0] ⊗ b` into `B' = {B | e₂ ᵥ* B = 0}`. -/
def matTwoRowsW64 (w : Fin 2 → K) (b : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  vecMulVec ![w 0, w 1, 0] b

lemma matrix_eq_sum_vecMulVec_cols_w64 (W : Matrix (Fin 3) (Fin 3) K) :
    W = ∑ s : Fin 3, vecMulVec (W *ᵥ Pi.single s 1) (Pi.single s 1) := by
  ext r c; simp [Matrix.sum_apply, vecMulVec, Matrix.mulVec_single, Pi.single_apply]

/-- Block-diagonal evaluation map `(Fin 3 → S_act) →ₗ (B'' →ₗ Fin 3 → K)`. -/
def evBMapW64 (S_act B'' : Submodule K (Matrix (Fin 3) (Fin 3) K)) :
    (Fin 3 → S_act) →ₗ[K] (B'' →ₗ[K] (Fin 3 → K)) where
  toFun A_tup := {
    toFun := fun B r => ∑ j : Fin 3, ((A_tup j).1 * B.1) r j
    map_add' := fun _ _ => by ext r; simp [Matrix.mul_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by ext r; simp [smul_eq_mul, Finset.mul_sum] }
  map_add' _ _ := LinearMap.ext fun _ => by ext r; simp [Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by ext r; simp [smul_eq_mul, Finset.mul_sum]

private theorem family_free_w64 (k X I : Type*) [Field k] [AddCommGroup X] [Module k X]
    [Fintype I] (b : I → X)
    (h : ∀ c : I → k, (∑ i, c i • b i) = 0 → ∀ i, c i = 0) :
    LinearIndependent k b :=
  Fintype.linearIndependent_iff.mpr h

set_option maxHeartbeats 800000 in
lemma evB_block_triangular_li_w64 (S_act B'' : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hS_col2 : ∀ A ∈ S_act, A *ᵥ Pi.single 2 1 = 0)
    (v0 v₁ v_hat : Fin 2 → K) (hv₁ : v0 ⬝ᵥ v₁ = 1) (hv_hat_dot : v0 ⬝ᵥ v_hat = 0)
    (hhat_B'' : ∀ b, matTwoRowsW64 v_hat b ∈ B'')
    (f_mat : (Fin 3 → K) →ₗ[K] S_act) (hf_eq : ∀ u, (f_mat u).1 = matTwoColsW64 u v0)
    {d m : ℕ} (M_star : Fin d → Matrix (Fin 3) (Fin 3) K) (hM_mem : ∀ i, M_star i ∈ S_act)
    (hM_li : LinearIndependent K (fun i : Fin d => M_star i *ᵥ ![v_hat 0, v_hat 1, 0]))
    (b_bot z_bot : Fin m → (Fin 3 → K)) (hb_B'' : ∀ k, matTwoRowsW64 v₁ (b_bot k) ∈ B'')
    (hz_dot : ∀ k k', b_bot k ⬝ᵥ z_bot k' = if k = k' then 1 else 0) :
    3 * m + 3 * d ≤ finrank K (evBMapW64 S_act B'').range := by
  let Ev_B := evBMapW64 S_act B''
  have h_v1_eval : ∀ u w b r, (matTwoColsW64 u v0 * matTwoRowsW64 w b) r = (v0 ⬝ᵥ w * u r) • b := fun u w b r => by
    ext c; simp [matTwoColsW64, matTwoRowsW64, Matrix.mul_apply, vecMulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  let g_fam : (Fin 3 × Fin m) ⊕ (Fin d × Fin 3) → Ev_B.range := fun p => match p with
    | .inl ⟨r, k⟩ => ⟨Ev_B (fun j => z_bot k j • f_mat (Pi.single r 1)), ⟨_, rfl⟩⟩
    | .inr ⟨i, c⟩ => ⟨Ev_B (fun j => (Pi.single c (1 : K) : Fin 3 → K) j • ⟨M_star i, hM_mem i⟩), ⟨_, rfl⟩⟩
  have hli : LinearIndependent K g_fam := by
    refine family_free_w64 K Ev_B.range _ g_fam ?_
    intro coef hsum
    have hsum1 : (∑ i, coef i • (g_fam i).1) = (0 : B'' →ₗ[K] Fin 3 → K) := by
      have hs := congrArg Subtype.val hsum
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using hs
    have hcoef_hat : ∀ i c, coef (.inr ⟨i, c⟩) = 0 := by
      have h0 : ∀ c : Fin 3, (∑ i : Fin d, coef (.inr ⟨i, c⟩) • (M_star i *ᵥ ![v_hat 0, v_hat 1, 0])) = 0 := fun c => by
        have hev := congrArg (fun y : B'' →ₗ[K] Fin 3 → K => y ⟨matTwoRowsW64 v_hat (Pi.single c 1), hhat_B'' _⟩) hsum1
        rw [LinearMap.sum_apply, Fintype.sum_sum_type] at hev
        simp only [LinearMap.smul_apply, LinearMap.zero_apply] at hev
        have hinl0 : (∑ rk : Fin 3 × Fin m, coef (.inl rk) • ((g_fam (.inl rk)).1 ⟨matTwoRowsW64 v_hat (Pi.single c 1), hhat_B'' _⟩)) = 0 :=
          Finset.sum_eq_zero (fun ⟨r, k⟩ _ => by
            ext row; simp only [g_fam, Ev_B, evBMapW64, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hterm : ∀ j : Fin 3, ((z_bot k j • (f_mat (Pi.single r 1)).1) * matTwoRowsW64 v_hat (Pi.single c 1)) row j = 0 := fun j => by
              have hv := congrFun (h_v1_eval (Pi.single r 1) v_hat (Pi.single c 1) row) j
              have hf1 : (z_bot k j • (f_mat (Pi.single r 1)).1) * matTwoRowsW64 v_hat (Pi.single c 1) =
                  z_bot k j • (matTwoColsW64 (Pi.single r 1) v0 * matTwoRowsW64 v_hat (Pi.single c 1)) := by rw [Matrix.smul_mul, hf_eq]
              rw [hf1, Matrix.smul_apply, hv, hv_hat_dot, zero_mul, zero_smul, Pi.zero_apply, smul_zero]
            simp_rw [hterm, Finset.sum_const_zero, mul_zero])
        rw [hinl0, zero_add] at hev
        ext row; have hrow := congrFun hev row
        rw [Finset.sum_apply] at hrow
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow ⊢
        have hcol_ev : ∀ i c', ((g_fam (.inr ⟨i, c'⟩)).1 ⟨matTwoRowsW64 v_hat (Pi.single c 1), hhat_B'' _⟩) row =
            if c' = c then (M_star i *ᵥ ![v_hat 0, v_hat 1, 0]) row else 0 := fun i c' => by
          change (∑ j : Fin 3, (((Pi.single c' (1 : K) : Fin 3 → K) j • M_star i) * matTwoRowsW64 v_hat (Pi.single c 1)) row j) = _
          rw [Finset.sum_eq_single c']
          · simp only [Pi.single_eq_same, one_smul, Matrix.mul_apply, matTwoRowsW64, vecMulVec, Matrix.of_apply, Fin.sum_univ_three]
            have hM2 : M_star i row 2 = 0 := by
              simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] using congrFun (hS_col2 (M_star i) (hM_mem i)) row
            by_cases hc' : c' = c
            · subst hc'; simp [hM2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            · simp [hc']
          · intro j _ hne; simp [hne]
          · intro hm; exact False.elim (hm (Finset.mem_univ c'))
        rw [Fintype.sum_prod_type] at hrow
        simpa [hcol_ev] using hrow
      exact fun i c => Fintype.linearIndependent_iff.mp hM_li (fun i => coef (.inr ⟨i, c⟩)) (h0 c) i
    have hcoef_rk : ∀ r k, coef (.inl ⟨r, k⟩) = 0 := fun r k => by
      have hev := congrArg (fun y : B'' →ₗ[K] Fin 3 → K => y ⟨matTwoRowsW64 v₁ (b_bot k), hb_B'' k⟩ r) hsum1
      rw [LinearMap.sum_apply, Finset.sum_apply, Fintype.sum_sum_type] at hev
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply] at hev
      have hinr0 : (∑ mc : Fin d × Fin 3, coef (.inr mc) * ((g_fam (.inr mc)).1 ⟨matTwoRowsW64 v₁ (b_bot k), hb_B'' k⟩ r)) = 0 :=
        Finset.sum_eq_zero (fun ⟨i, c⟩ _ => by rw [hcoef_hat i c, zero_mul])
      rw [hinr0, add_zero] at hev
      have hcalc : ∀ r' k', ((g_fam (.inl ⟨r', k'⟩)).1 ⟨matTwoRowsW64 v₁ (b_bot k), hb_B'' k⟩ r) = if r' = r ∧ k' = k then 1 else 0 := fun r' k' => by
        simp only [g_fam, Ev_B, evBMapW64, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul]
        have hterm : ∀ j : Fin 3, ((z_bot k' j • (f_mat (Pi.single r' (1 : K) : Fin 3 → K)).1) * matTwoRowsW64 v₁ (b_bot k)) r j =
            z_bot k' j * ((Pi.single r' (1 : K) : Fin 3 → K) r * b_bot k j) := fun j => by
          have hv := congrFun (h_v1_eval (Pi.single r' (1 : K) : Fin 3 → K) v₁ (b_bot k) r) j
          have hf1 : (z_bot k' j • (f_mat (Pi.single r' (1 : K) : Fin 3 → K)).1) * matTwoRowsW64 v₁ (b_bot k) =
              z_bot k' j • (matTwoColsW64 (Pi.single r' (1 : K) : Fin 3 → K) v0 * matTwoRowsW64 v₁ (b_bot k)) := by rw [Matrix.smul_mul, hf_eq]
          rw [hf1, Matrix.smul_apply, hv, hv₁, one_mul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        simp_rw [hterm]
        rw [show (∑ j : Fin 3, z_bot k' j * ((Pi.single r' (1 : K) : Fin 3 → K) r * b_bot k j)) = (Pi.single r' (1 : K) : Fin 3 → K) r * (b_bot k ⬝ᵥ z_bot k') from by
          rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring), hz_dot k k']
        by_cases hr : r' = r <;> by_cases hk : k' = k
        · subst hr; subst hk; simp
        · simp [hr, hk, Ne.symm hk]
        · simp [hr, hk]
        · simp [hr, hk, Ne.symm hk]
      rw [Finset.sum_eq_single (r, k)] at hev
      · rw [hcalc r k] at hev; simpa using hev
      · intro x _ hne; rw [hcalc x.1 x.2]; simp [show ¬(x.1 = r ∧ x.2 = k) from fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    intro p; rcases p with ⟨r, k⟩ | ⟨i, c⟩ <;> [exact hcoef_rk r k; exact hcoef_hat i c]
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_sum] at hle; simp only [Fintype.card_prod, Fintype.card_fin] at hle
  change 3 * m + d * 3 ≤ finrank K (evBMapW64 S_act B'').range at hle; omega

lemma linearIndependent_pair_fin2_w64 {v0 v1 : Fin 2 → K} (hv0 : v0 ≠ 0) (hnp : ∀ c : K, v1 ≠ c • v0) :
    LinearIndependent K ![v0, v1] := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hf1 : f 1 = 0 := by
    by_contra h1; apply hnp (-(f 1)⁻¹ * f 0)
    ext k; have hk := congrFun hf k
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    calc v1 k = (f 1)⁻¹ * (f 1 * v1 k) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
      _ = (f 1)⁻¹ * (-(f 0 * v0 k)) := by rw [eq_neg_of_add_eq_zero_right hk]
      _ = (-(f 1)⁻¹ * f 0) * v0 k := by ring
  rw [Fin.sum_univ_two, hf1, zero_smul, add_zero] at hf
  have hf0 : f 0 = 0 := by by_contra h0; exact hv0 ((smul_eq_zero.mp hf).resolve_left h0)
  intro k; fin_cases k <;> [exact hf0; exact hf1]

lemma two_vec2_spans_mat32_contradict_w64 (S_act : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hS5 : finrank K S_act ≤ 5) (v0 v1 : Fin 2 → K) (hv0 : v0 ≠ 0) (hv1 : v1 ≠ 0)
    (hcol0 : ∀ u : Fin 3 → K, ∃ A ∈ S_act, ∀ (r : Fin 3) (k : Fin 2), A r ⟨k.1, by omega⟩ = u r * v0 k)
    (hcol1 : ∀ u : Fin 3 → K, ∃ A ∈ S_act, ∀ (r : Fin 3) (k : Fin 2), A r ⟨k.1, by omega⟩ = u r * v1 k) :
    ∃ lam : K, lam ≠ 0 ∧ v1 = lam • v0 := by
  by_contra! hnp
  have hli := linearIndependent_pair_fin2_w64 hv0 (fun c heq => hnp c (fun h0 => hv1 (by rw [heq, h0, zero_smul])) heq)
  let V2 : Matrix (Fin 2) (Fin 2) K := ![v0, v1]
  have hdet : V2.det ≠ 0 := fun hd => by
    obtain ⟨w, hw_ne, hw_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := V2.transpose)).mpr (by simpa using hd)
    rw [Matrix.mulVec_transpose] at hw_mul
    have hcomb : w 0 • v0 + w 1 • v1 = 0 := by
      ext k; simpa [Matrix.vecMul, dotProduct, V2, Fin.sum_univ_two] using congrFun hw_mul k
    exact hw_ne (funext (Fintype.linearIndependent_iff.mp hli w (by simpa [Fin.sum_univ_two] using hcomb)))
  let V2_inv := V2⁻¹
  have hV2_inv : V2_inv * V2 = 1 := Matrix.nonsing_inv_mul V2 (isUnit_iff_ne_zero.mpr hdet)
  have hmem_E : ∀ (r : Fin 3) (k : Fin 2), ∃ A ∈ S_act, ∀ (r' : Fin 3) (k' : Fin 2),
      A r' ⟨k'.1, by omega⟩ = (if r' = r ∧ k' = k then 1 else 0) := fun r k => by
    obtain ⟨A₀', hA₀_mem, hA₀_eq⟩ := hcol0 (Pi.single r (1 : K) : Fin 3 → K)
    obtain ⟨A₁', hA₁_mem, hA₁_eq⟩ := hcol1 (Pi.single r (1 : K) : Fin 3 → K)
    refine ⟨V2_inv k 0 • A₀' + V2_inv k 1 • A₁', S_act.add_mem (S_act.smul_mem _ hA₀_mem) (S_act.smul_mem _ hA₁_mem),
      fun r' k' => ?_⟩
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hA₀_eq r' k', hA₁_eq r' k']
    have h1 : V2_inv k 0 * ((Pi.single r (1 : K) : Fin 3 → K) r' * v0 k') +
        V2_inv k 1 * ((Pi.single r (1 : K) : Fin 3 → K) r' * v1 k') = (Pi.single r (1 : K) : Fin 3 → K) r' * (V2_inv * V2) k k' := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      change V2_inv k 0 * ((Pi.single r (1 : K) : Fin 3 → K) r' * v0 k') +
        V2_inv k 1 * ((Pi.single r (1 : K) : Fin 3 → K) r' * v1 k') =
        (Pi.single r (1 : K) : Fin 3 → K) r' * (V2_inv k 0 * v0 k' + V2_inv k 1 * v1 k'); ring
    rw [h1, hV2_inv, Matrix.one_apply]
    by_cases hr : r' = r <;> by_cases hk : k' = k
    · subst hr; subst hk; simp
    · simp [hr, hk, Ne.symm hk]
    · simp [hr, hk]
    · simp [hr, hk, Ne.symm hk]
  choose E_b hE_mem hE_val using hmem_E
  have hli6 : LinearIndependent K (fun p : Fin 3 × Fin 2 => (⟨E_b p.1 p.2, hE_mem p.1 p.2⟩ : S_act)) := by
    rw [Fintype.linearIndependent_iff]; intro f hf ⟨r, k⟩
    have hv := congrArg (fun x : S_act => x.1 r ⟨k.1, by omega⟩) hf
    simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Submodule.coe_zero, Matrix.zero_apply] at hv
    have hsum : (∑ x : Fin 3 × Fin 2, f x * E_b x.1 x.2 r ⟨k.1, by omega⟩) = f (r, k) := by
      rw [Finset.sum_eq_single (r, k)]
      · rw [hE_val r k r k]; simp
      · intro x _ hne; rw [hE_val x.1 x.2 r k]; simp [show ¬(r = x.1 ∧ k = x.2) from fun ⟨h1, h2⟩ => hne (Prod.ext h1.symm h2.symm)]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum] at hv; exact hv
  have h6 := hli6.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h6
  omega

lemma drop_outside_term_of_rk_le_two_w64 (A'' B' : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hA''_col2 : ∀ A ∈ A'', A *ᵥ Pi.single 2 1 = 0)
    (hB'_01 : ∀ (k : Fin 2) (c : Fin 3), Matrix.single ⟨k.1, by omega⟩ c 1 ∈ B')
    {d : ℕ} (s : Fin d) {rk : ℕ}
    (aG bG : Fin 9 → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (pG qG : Fin 9 → (Fin 3 → K))
    (U_O V_O : Fin d → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (W_O : Fin d → Matrix (Fin 3) (Fin 3) K)
    (hform : ∀ A ∈ A'', ∀ B ∈ B',
      A * B = ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (pG i) (qG i) +
              ∑ s' : Fin d, (U_O s' A * V_O s' B) • W_O s')
    (b_s : Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (p_s q_s : Fin rk → (Fin 3 → K))
    (hrep : ∀ A ∈ A'', ∀ B ∈ B',
      (U_O s A * V_O s B) • W_O s = ∑ t : Fin rk, (U_O s A * b_s B) • vecMulVec (p_s t) (q_s t)) :
    3 * finrank K A'' ≤ 9 + 3 * (d - 1) + rk := by
  have hB'_cov : ∀ k j₀ : Fin 3, (∀ A ∈ A'', A *ᵥ Pi.single k 1 = 0) ∨ Matrix.single k j₀ 1 ∈ B' := fun k j₀ => by
    fin_cases k <;> [exact Or.inr (hB'_01 0 j₀); exact Or.inr (hB'_01 1 j₀); exact Or.inl hA''_col2]
  let M' := 9 + (d - 1) * 3 + rk
  let sEquiv : {s' : Fin d // s' ≠ s} ≃ Fin (d - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
  let enc2 : (Fin 9 ⊕ (Fin (d - 1) × Fin 3)) ⊕ Fin rk ≃ Fin M' :=
    ((((Equiv.refl (Fin 9)).sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr (Equiv.refl (Fin rk))).trans finSumFinEquiv
  let a' : Fin M' → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun m =>
    match enc2.symm m with | .inl (.inl i) => aG i | .inl (.inr ⟨s', _⟩) => U_O (sEquiv.symm s').1 | .inr _ => U_O s
  let b' : Fin M' → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun m =>
    match enc2.symm m with | .inl (.inl i) => bG i | .inl (.inr ⟨s', _⟩) => V_O (sEquiv.symm s').1 | .inr _ => b_s
  let p' : Fin M' → (Fin 3 → K) := fun m =>
    match enc2.symm m with | .inl (.inl i) => pG i | .inl (.inr ⟨s', j⟩) => (W_O (sEquiv.symm s').1) *ᵥ Pi.single j 1 | .inr t => p_s t
  let q' : Fin M' → (Fin 3 → K) := fun m =>
    match enc2.symm m with | .inl (.inl i) => qG i | .inl (.inr ⟨_, j⟩) => Pi.single j 1 | .inr t => q_s t
  have hform' : ∀ A ∈ A'', ∀ B ∈ B', A * B = ∑ m : Fin M', (a' m A * b' m B) • vecMulVec (p' m) (q' m) := fun A hA B hB => by
    rw [hform A hA B hB, ← Equiv.sum_comp enc2, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]; congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_); simp [a', b', p', q']
    · rw [← Finset.add_sum_erase Finset.univ (fun s' : Fin d => (U_O s' A * V_O s' B) • W_O s') (Finset.mem_univ s), add_comm]; congr 1
      · rw [Fintype.sum_prod_type]; symm
        calc ∑ s' : Fin (d - 1), ∑ j : Fin 3, (a' (enc2 (.inl (.inr ⟨s', j⟩))) A * b' (enc2 (.inl (.inr ⟨s', j⟩))) B) •
              vecMulVec (p' (enc2 (.inl (.inr ⟨s', j⟩)))) (q' (enc2 (.inl (.inr ⟨s', j⟩))))
            = ∑ s' : Fin (d - 1), (U_O (sEquiv.symm s').1 A * V_O (sEquiv.symm s').1 B) • W_O (sEquiv.symm s').1 := by
              refine Finset.sum_congr rfl (fun s' _ => ?_)
              have hW := matrix_eq_sum_vecMulVec_cols_w64 (W_O (sEquiv.symm s').1)
              calc ∑ j : Fin 3, (a' (enc2 (.inl (.inr ⟨s', j⟩))) A * b' (enc2 (.inl (.inr ⟨s', j⟩))) B) •
                    vecMulVec (p' (enc2 (.inl (.inr ⟨s', j⟩)))) (q' (enc2 (.inl (.inr ⟨s', j⟩))))
                  = ∑ j : Fin 3, (U_O (sEquiv.symm s').1 A * V_O (sEquiv.symm s').1 B) •
                      vecMulVec ((W_O (sEquiv.symm s').1) *ᵥ Pi.single j 1) (Pi.single j 1) := by
                    refine Finset.sum_congr rfl (fun j _ => ?_); simp [a', b', p', q']
                _ = (U_O (sEquiv.symm s').1 A * V_O (sEquiv.symm s').1 B) • W_O (sEquiv.symm s').1 := by
                    rw [← Finset.smul_sum, ← hW]
          _ = ∑ s' : {s' : Fin d // s' ≠ s}, (U_O s'.1 A * V_O s'.1 B) • W_O s'.1 :=
              Equiv.sum_comp sEquiv.symm (fun x : {s' : Fin d // s' ≠ s} => (U_O x.1 A * V_O x.1 B) • W_O x.1)
          _ = ∑ s' ∈ Finset.univ.erase s, (U_O s' A * V_O s' B) • W_O s' :=
              (Finset.sum_subtype (Finset.univ.erase s) (by intro x; simp) (fun x => (U_O x A * V_O x B) • W_O x)).symm
      · rw [hrep A hA B hB]; exact Finset.sum_congr rfl fun t _ => by simp [a', b', p', q']
  simpa [Nat.mul_comm 3 (d - 1)] using (u3_rank_bound_from_bilinear_w64 A'' B' a' b' p' q' hB'_cov hform').2

private noncomputable def encW64 (d : ℕ) : Fin 9 ⊕ (Fin d × Fin 3) ≃ Fin (9 + d * 3) :=
  (Equiv.sumCongr (Equiv.refl (Fin 9)) finProdFinEquiv).trans finSumFinEquiv

/-- Zero-slack `G` (`9` rank-`1` terms) + `d` outside terms on `A'' × B'`. -/
lemma zero_slack_outside_cols_in_A_w64 (A'' B' : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hA''_col2 : ∀ A ∈ A'', A *ᵥ Pi.single 2 1 = 0)
    (hB'_01 : ∀ (k : Fin 2) (c : Fin 3), Matrix.single ⟨k.1, by omega⟩ c 1 ∈ B')
    (hB'_row2 : ∀ B ∈ B', ∀ c : Fin 3, B 2 c = 0) {d : ℕ}
    (aG bG : Fin 9 → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (pG qG : Fin 9 → (Fin 3 → K))
    (U_O V_O : Fin d → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (W_O : Fin d → Matrix (Fin 3) (Fin 3) K)
    (hform : ∀ A ∈ A'', ∀ B ∈ B', A * B = ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (pG i) (qG i) + ∑ s : Fin d, (U_O s A * V_O s B) • W_O s) :
    let enc := encW64 d
    let aM : Fin (9 + d * 3) → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun m => match enc.symm m with | .inl i => aG i | .inr ⟨s, _⟩ => U_O s
    let qM : Fin (9 + d * 3) → (Fin 3 → K) := fun m => match enc.symm m with | .inl i => qG i | .inr ⟨_, j⟩ => Pi.single j 1
    Function.Injective (u3RowEvalMapW64 A'' aM qM) ∧ 3 * finrank K A'' ≤ 9 + 3 * d ∧
    (3 * finrank K A'' = 9 + 3 * d → finrank K A'' ≤ 5 →
      ∀ s : Fin d, ∃ (v : Fin 2 → K) (b₀ : Fin 3 → K), v ≠ 0 ∧ b₀ ≠ 0 ∧
        (∀ (k : Fin 2) (c : Fin 3), V_O s (Matrix.single ⟨k.1, by omega⟩ c 1) = v k * b₀ c) ∧
        (∀ u : Fin 3 → K, ∃ A ∈ A'', ∀ (r : Fin 3) (k : Fin 2), A r ⟨k.1, by omega⟩ = u r * v k)) := by
  intro enc aM qM
  have hB'_cov : ∀ k j₀ : Fin 3, (∀ A ∈ A'', A *ᵥ Pi.single k 1 = 0) ∨ Matrix.single k j₀ 1 ∈ B' := fun k j₀ => by
    fin_cases k <;> [exact Or.inr (hB'_01 0 j₀); exact Or.inr (hB'_01 1 j₀); exact Or.inl hA''_col2]
  let bM : Fin (9 + d * 3) → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun m =>
    match enc.symm m with | .inl i => bG i | .inr ⟨s, _⟩ => V_O s
  let pM : Fin (9 + d * 3) → (Fin 3 → K) := fun m =>
    match enc.symm m with | .inl i => pG i | .inr ⟨s, j⟩ => (W_O s) *ᵥ Pi.single j 1
  have hformM : ∀ A ∈ A'', ∀ B ∈ B',
      A * B = ∑ m : Fin (9 + d * 3), (aM m A * bM m B) • vecMulVec (pM m) (qM m) := fun A hA B hB => by
    rw [hform A hA B hB, ← Equiv.sum_comp enc (fun m => (aM m A * bM m B) • vecMulVec (pM m) (qM m)), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl (fun i _ => ?_); simp [aM, bM, pM, qM]
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl (fun s _ => ?_)
      have hW := matrix_eq_sum_vecMulVec_cols_w64 (W_O s)
      calc (U_O s A * V_O s B) • W_O s
          = ∑ j : Fin 3, (U_O s A * V_O s B) • vecMulVec ((W_O s) *ᵥ Pi.single j 1) (Pi.single j 1) := by
            conv_lhs => rw [hW]; simp only [Finset.smul_sum]
        _ = ∑ j : Fin 3, (aM (enc (.inr ⟨s, j⟩)) A * bM (enc (.inr ⟨s, j⟩)) B) •
              vecMulVec (pM (enc (.inr ⟨s, j⟩))) (qM (enc (.inr ⟨s, j⟩))) := by
            refine Finset.sum_congr rfl (fun j _ => ?_); simp [aM, bM, pM, qM]
  obtain ⟨hinjM, hleM_raw⟩ := u3_rank_bound_from_bilinear_w64 A'' B' aM bM pM qM hB'_cov hformM
  have hleM : 3 * finrank K A'' ≤ 9 + 3 * d := by omega
  refine ⟨hinjM, hleM, fun hdim hA5 s => ?_⟩
  have hsurjM : Function.Surjective (u3RowEvalMapW64 A'' aM qM) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj hinjM, Module.finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]; omega)
  have hW_rk3 : finrank K (W_O s).mulVecLin.range = 3 := by
    have hle3 : finrank K (W_O s).mulVecLin.range ≤ 3 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    by_contra! hlt
    let rk := finrank K (W_O s).mulVecLin.range
    let bR := Module.finBasisOfFinrankEq K (W_O s).mulVecLin.range rfl
    have hcR_ex : ∀ j : Fin 3, ∃ c : Fin rk → K, (W_O s) *ᵥ Pi.single j 1 = ∑ t : Fin rk, c t • (bR t).1 := fun j =>
      ⟨fun t => bR.repr ⟨(W_O s) *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ t, by
        have hsr := congrArg Subtype.val (bR.sum_repr ⟨(W_O s) *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hsr; exact hsr.symm⟩
    choose cR hcR using hcR_ex
    have hW0 : W_O s = ∑ t : Fin rk, vecMulVec (bR t).1 (fun j => cR j t) := by
      ext r j; have hj := congrFun (hcR j) r
      calc W_O s r j = (W_O s *ᵥ Pi.single j 1) r := by simp [Matrix.mulVec_single]
        _ = ∑ t : Fin rk, cR j t * (bR t).1 r := by simpa [Finset.sum_apply, smul_eq_mul] using hj
        _ = (∑ t : Fin rk, vecMulVec (bR t).1 (fun j => cR j t)) r j := by simp [Matrix.sum_apply, vecMulVec, mul_comm]
    have hbnd := drop_outside_term_of_rk_le_two_w64 A'' B' hA''_col2 hB'_01 s aG bG pG qG U_O V_O W_O hform
      (V_O s) (fun t => (bR t).1) (fun t j => cR j t) (fun A _ B _ => by conv_lhs => rw [hW0, Finset.smul_sum])
    have hd_pos : 1 ≤ d := Fin.pos s
    omega
  have hcol_in : ∀ (u : Fin 3 → K) (c : Fin 3), ∃ A ∈ A'', ∀ (r : Fin 3) (k : Fin 2), A r ⟨k.1, by omega⟩ = u r * V_O s (Matrix.single ⟨k.1, by omega⟩ c 1) := fun u c => by
    have hsurjW : Function.Surjective (W_O s).mulVecLin := by
      rw [← LinearMap.range_eq_top]; exact Submodule.eq_top_of_finrank_eq (by rw [hW_rk3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    obtain ⟨t, ht⟩ := hsurjW u
    obtain ⟨A_tup, hA_tup⟩ := hsurjM (fun m => match enc.symm m with | .inl _ => 0 | .inr ⟨s', j⟩ => if s' = s then t j else 0)
    refine ⟨(A_tup c).1, (A_tup c).2, fun r k => ?_⟩
    have hid := congrFun (u3_eval_identity_w64 A'' B' aM bM pM qM hformM A_tup (hB'_01 k c)) r
    have hlhs : (∑ j : Fin 3, ((A_tup j).1 * (Matrix.single (⟨k.1, by omega⟩ : Fin 3) c (1 : K) : Matrix (Fin 3) (Fin 3) K)) r j) = (A_tup c).1 r ⟨k.1, by omega⟩ := by
      have hstep : ∀ j : Fin 3, ((A_tup j).1 * (Matrix.single (⟨k.1, by omega⟩ : Fin 3) c (1 : K) : Matrix (Fin 3) (Fin 3) K)) r j =
          if j = c then (A_tup c).1 r ⟨k.1, by omega⟩ else 0 := fun j => by
        by_cases hj : j = c
        · subst hj; simp [Matrix.mul_apply, Matrix.single_apply]
        · simp only [hj, ite_false, Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hj]
      simp_rw [hstep, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hrhs : (∑ m : Fin (9 + d * 3), (bM m (Matrix.single ⟨k.1, by omega⟩ c 1) * u3RowEvalMapW64 A'' aM qM A_tup m) • pM m) r = u r * V_O s (Matrix.single ⟨k.1, by omega⟩ c 1) := by
      rw [hA_tup, ← Equiv.sum_comp enc (fun m => (bM m (Matrix.single ⟨k.1, by omega⟩ c 1) * (match enc.symm m with | .inl _ => 0 | .inr ⟨s', j⟩ => if s' = s then t j else 0)) • pM m), Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      rw [Finset.sum_eq_zero (fun i _ => by simp), zero_add, Fintype.sum_prod_type, Finset.sum_eq_single s]
      · have hW := congrFun ht r; change (∑ j : Fin 3, W_O s r j * t j) = u r at hW
        simp only [bM, pM, Equiv.symm_apply_apply, ite_true, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        rw [← hW, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      · intro s' _ hne; exact Finset.sum_eq_zero fun j _ => by simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ s))
    rw [← hlhs, hid]; exact hrhs
  let colV : Fin 3 → (Fin 2 → K) := fun c k => V_O s (Matrix.single ⟨k.1, by omega⟩ c 1)
  have hcol_ne0 : ∃ c₀ : Fin 3, colV c₀ ≠ 0 := by
    by_contra! h0
    have hV0_B' : ∀ B ∈ B', V_O s B = 0 := fun B hB => by
      have hB_dec : B = ∑ k : Fin 2, ∑ c : Fin 3, B ⟨k.1, by omega⟩ c • Matrix.single (⟨k.1, by omega⟩ : Fin 3) c 1 := by
        ext r c; have hB2 : B 2 c = 0 := hB'_row2 B hB c
        fin_cases r <;> simp [hB2, Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
      rw [hB_dec]; simp only [map_sum, map_smul]; apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro c _; have hc0 := congrFun (h0 c) k; simp [colV] at hc0; rw [hc0, smul_zero]
    have hbnd := drop_outside_term_of_rk_le_two_w64 A'' B' hA''_col2 hB'_01 s aG bG pG qG U_O V_O W_O hform
      (0 : Matrix (Fin 3) (Fin 3) K →ₗ[K] K) Fin.elim0 Fin.elim0
      (fun A _ B hB => by simp [hV0_B' B hB])
    have hd_pos : 1 ≤ d := Fin.pos s
    omega
  obtain ⟨c₀, hc₀⟩ := hcol_ne0
  have hcol_prop' : ∀ c : Fin 3, ∃ lamc : K, colV c = lamc • colV c₀ := fun c => by
    by_cases hcz : colV c = 0
    · exact ⟨0, by rw [hcz, zero_smul]⟩
    · obtain ⟨lamc, _, hlamc⟩ := two_vec2_spans_mat32_contradict_w64 A'' hA5 (colV c₀) (colV c) hc₀ hcz
        (fun u => hcol_in u c₀) (fun u => hcol_in u c)
      exact ⟨lamc, hlamc⟩
  choose b₀ hb₀ using hcol_prop'
  have hb₀_ne : b₀ ≠ 0 := fun h0 => hc₀ (by have := hb₀ c₀; rw [h0, Pi.zero_apply, zero_smul] at this; exact this)
  refine ⟨colV c₀, b₀, hc₀, hb₀_ne, fun k c => ?_, fun u => hcol_in u c₀⟩
  have hc := congrFun (hb₀ c) k; simpa [colV, mul_comm] using hc

end PivotAndU3AuxW64

section Thm59OneTwoThreeAuxW64

variable {K : Type uK} [Field K]

/-- Eliminates `|J_+| ∈ {9, 10, 11}` (`Thm 59.1–59.3`, `r21_round59_3col_440_330_b0.md`) over
    **arbitrary `[Field K]`**. -/
lemma thm59_123_active_eq_twelve_w64 {J : Type*} [Fintype J] (hJ12 : Fintype.card J = 12)
    (aG bG : Fin 9 → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (pG qG : Fin 9 → (Fin 3 → K))
    (U_J V_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (u_J v_J : J → (Fin 3 → K))
    (hform_all : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      A * B = ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (pG i) (qG i) +
              ∑ t : J, (U_J t A * V_J t B) • W_J t)
    (hG_kill_e2 : ∀ i : Fin 9, ∀ b : Fin 3 → K, bG i (vecMulVec (Pi.single 2 1) b) = 0)
    (hU_col2 : ∀ t : J, ∀ a : Fin 3 → K, U_J t (vecMulVec a (Pi.single 2 1)) = u_J t ⬝ᵥ a)
    (hV_row2 : ∀ t : J, ∀ b : Fin 3 → K, V_J t (vecMulVec (Pi.single 2 1) b) = v_J t ⬝ᵥ b) :
    ∀ t : J, v_J t ≠ 0 := by
  classical
  let e₂ : Fin 3 → K := Pi.single 2 1
  let A₀ : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
    { carrier := {A | A *ᵥ e₂ = 0}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB => by change (A + B) *ᵥ e₂ = 0; rw [Matrix.add_mulVec, hA, hB, add_zero]
      smul_mem' := fun r {A} hA => by change (r • A) *ᵥ e₂ = 0; rw [Matrix.smul_mulVec, hA, smul_zero] }
  let B' : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
    { carrier := {B | e₂ ᵥ* B = 0}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB => by change e₂ ᵥ* (A + B) = 0; rw [Matrix.vecMul_add, hA, hB, add_zero]
      smul_mem' := fun r {A} hA => by change e₂ ᵥ* (r • A) = 0; rw [Matrix.vecMul_smul, hA, smul_zero] }
  have hA0_dim : finrank K A₀ = 6 := by
    let φ : A₀ →ₗ[K] Matrix (Fin 3) (Fin 2) K := {
      toFun := fun A r k => A.1 r ⟨k.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hbij : Function.Bijective φ := ⟨fun X Y hXY => Subtype.ext (Matrix.ext fun r c => by
      fin_cases c
      · exact congrFun (congrFun hXY r) 0
      · exact congrFun (congrFun hXY r) 1
      · have hX := congrFun X.2 r; have hY := congrFun Y.2 r
        simp only [Matrix.mulVec, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply] at hX hY
        simpa using hX.trans hY.symm),
      fun M => ⟨⟨Matrix.of (fun r c => if h : c.1 < 2 then M r ⟨c.1, h⟩ else 0),
        by ext r; simp [Matrix.mulVec, dotProduct, e₂, Fin.sum_univ_three]⟩,
        by ext r k; change (if h : k.1 < 2 then M r ⟨k.1, h⟩ else 0) = M r k; simp [k.isLt]⟩⟩
    rw [(LinearEquiv.ofBijective φ hbij).finrank_eq, Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin]
  have hB'_01 : ∀ (k : Fin 2) (c : Fin 3), Matrix.single (⟨k.1, by omega⟩ : Fin 3) c (1 : K) ∈ B' := fun k c => by
    ext j; change (e₂ ᵥ* Matrix.single (⟨k.1, by omega⟩ : Fin 3) c (1 : K)) j = 0
    fin_cases k <;> simp [Matrix.vecMul, dotProduct, e₂, Matrix.single_apply, Fin.sum_univ_three]
  have h_e2_exact : ∀ A b, A * vecMulVec e₂ b = ∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t := fun A b => by
    have h := hform_all A (vecMulVec e₂ b)
    have hg0 : (∑ i : Fin 9, (aG i A * bG i (vecMulVec e₂ b)) • vecMulVec (pG i) (qG i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hG_kill_e2 i b, mul_zero, zero_smul]
    rw [hg0, zero_add] at h; rw [h]; exact Finset.sum_congr rfl fun t _ => by rw [hV_row2]
  have h_vec_prod : ∀ a b : Fin 3 → K, vecMulVec a b = ∑ t : J, ((u_J t ⬝ᵥ a) * (v_J t ⬝ᵥ b)) • W_J t := fun a b => by
    have h := h_e2_exact (vecMulVec a e₂) b
    rw [show vecMulVec a e₂ * vecMulVec e₂ b = vecMulVec a b from by ext r c; simp [Matrix.mul_apply, vecMulVec, e₂, Fin.sum_univ_three]] at h
    rw [h]; exact Finset.sum_congr rfl fun t _ => by rw [hU_col2]
  have h_couple : ∀ A ∈ A₀, ∀ b : Fin 3 → K, ∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t = 0 := fun A hA b => by
    have h := h_e2_exact A b
    have hlhs : A * vecMulVec e₂ b = 0 := by
      ext r c; have hAe := congrFun hA r; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.zero_apply] at hAe ⊢
      calc ∑ k : Fin 3, A r k * (e₂ k * b c) = (∑ k : Fin 3, A r k * e₂ k) * b c := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [show (∑ k : Fin 3, A r k * e₂ k) = (A *ᵥ e₂) r from rfl, hAe, zero_mul]
    rw [hlhs] at h; exact h.symm
  let Jplus : Type _ := {t : J // v_J t ≠ 0}
  have hW_surj : Function.Surjective (fun x : Jplus → K => ∑ t : Jplus, x t • W_J t.1) := fun M => by
    rw [matrix_eq_sum_vecMulVec_cols_w64 M]
    have hex_s : ∀ s : Fin 3, ∃ x : Jplus → K,
        (∑ t : Jplus, x t • W_J t.1) = vecMulVec (M *ᵥ Pi.single s 1) (Pi.single s 1) := fun s =>
      ⟨fun t => (u_J t.1 ⬝ᵥ (M *ᵥ Pi.single s 1)) * (v_J t.1 ⬝ᵥ Pi.single s 1), by
        have hv := h_vec_prod (M *ᵥ Pi.single s 1) (Pi.single s 1)
        rw [hv, ← Finset.sum_subtype (Finset.univ.filter (fun t : J => v_J t ≠ 0)) (by intro t; simp)
          (fun t => ((u_J t ⬝ᵥ (M *ᵥ Pi.single s 1)) * (v_J t ⬝ᵥ Pi.single s 1)) • W_J t), Finset.sum_filter]
        symm; refine Finset.sum_congr rfl (fun t _ => by split_ifs with h <;> [rfl; (have : v_J t = 0 := not_not.mp h; simp [this])])⟩
    choose x hx using hex_s
    exact ⟨∑ s : Fin 3, x s, by simp [Finset.sum_smul]; rw [Finset.sum_comm]; simp [hx]⟩
  let Φ_W : (Jplus → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun x => ∑ t : Jplus, x t • W_J t.1, map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hker_dim : finrank K Φ_W.ker + 9 = Fintype.card Jplus := by
    have hd := Φ_W.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hW_surj, finrank_top, Module.finrank_matrix, finrank_self, Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hd; omega
  have hJplus_ge9 : 9 ≤ Fintype.card Jplus := by omega
  let mapU : A₀ →ₗ[K] (Jplus → K) := { toFun := fun A t => U_J t.1 A.1, map_add' := fun _ _ => by ext t; simp [map_add], map_smul' := fun _ _ => by ext t; simp [map_smul] }
  let S_act : Submodule K (Matrix (Fin 3) (Fin 3) K) := mapU.ker.map A₀.subtype
  have hS_col2 : ∀ A ∈ S_act, A *ᵥ e₂ = 0 := fun A hA => Submodule.map_subtype_le A₀ mapU.ker hA
  have hS_kill : ∀ A ∈ S_act, ∀ t : J, v_J t ≠ 0 → U_J t A = 0 := by
    rintro A ⟨⟨A', _⟩, hker, rfl⟩ t ht; exact congrFun hker ⟨t, ht⟩
  have hS_ge : 15 ≤ Fintype.card Jplus + finrank K S_act := by
    have hmapU_le : finrank K mapU.range ≤ Fintype.card Jplus - 9 := by
      have hsub : ∀ c ∈ mapU.range, ∀ b : Fin 3 → K, (fun t => c t * (v_J t.1 ⬝ᵥ b)) ∈ Φ_W.ker := by
        rintro _ ⟨A, rfl⟩ b; change (∑ t : Jplus, (U_J t.1 A.1 * (v_J t.1 ⬝ᵥ b)) • W_J t.1) = 0
        rw [← h_couple A.1 A.2 b, ← Finset.sum_subtype (Finset.univ.filter (fun t : J => v_J t ≠ 0)) (by intro t; simp)
          (fun t => (U_J t A.1 * (v_J t ⬝ᵥ b)) • W_J t), Finset.sum_filter]
        symm; refine Finset.sum_congr rfl (fun t _ => by split_ifs with h <;> [rfl; (have : v_J t = 0 := not_not.mp h; simp [this])])
      exact (rref_pivot_dim_le_w64 (fun t : Jplus => v_J t.1) (fun t => t.2) Φ_W.ker mapU.range hsub).trans (by omega)
    have hd := mapU.finrank_range_add_finrank_ker
    change finrank K mapU.range + finrank K mapU.ker = finrank K A₀ at hd
    rw [hA0_dim, ← A₀.finrank_map_subtype_eq mapU.ker] at hd
    change finrank K mapU.range + finrank K S_act = 6 at hd; omega
  by_contra! hex_zero
  obtain ⟨t_z, ht_z⟩ := hex_zero
  have hJplus_le : Fintype.card Jplus ≤ 12 := (Fintype.card_subtype_le (fun t : J => v_J t ≠ 0)).trans_eq hJ12
  have hO_le : Fintype.card {t : J // v_J t = 0} ≤ 12 := (Fintype.card_subtype_le (fun t : J => v_J t = 0)).trans_eq hJ12
  have hJplus_compl : Fintype.card Jplus + Fintype.card {t : J // v_J t = 0} = 12 := by
    have hsp := Fintype.card_subtype_compl (fun t : J => v_J t = 0)
    change Fintype.card Jplus = Fintype.card J - Fintype.card {t : J // v_J t = 0} at hsp
    rw [hJ12] at hsp; omega
  have hJplus_lt12 : Fintype.card Jplus < 12 := by
    have hpos : 0 < Fintype.card {t : J // v_J t = 0} := Fintype.card_pos_iff.mpr ⟨⟨t_z, ht_z⟩⟩; omega
  let d := 12 - Fintype.card Jplus
  have hO_card : Fintype.card {t : J // v_J t = 0} = d := by omega
  let eO : Fin d ≃ {t : J // v_J t = 0} := (Fintype.equivFinOfCardEq hO_card).symm
  let U_O : Fin d → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun s => U_J (eO s).1
  let V_O : Fin d → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun s => V_J (eO s).1
  let W_O : Fin d → Matrix (Fin 3) (Fin 3) K := fun s => W_J (eO s).1
  have hform_S : ∀ A ∈ S_act, ∀ B ∈ B',
      A * B = ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (pG i) (qG i) +
              ∑ s : Fin d, (U_O s A * V_O s B) • W_O s := fun A hA B _ => by
    rw [hform_all A B]; congr 1
    rw [Equiv.sum_comp eO (fun t : {t : J // v_J t = 0} => (U_J t.1 A * V_J t.1 B) • W_J t.1),
      ← Finset.sum_subtype (Finset.univ.filter (fun t : J => v_J t = 0)) (by intro t; simp)
        (fun t => (U_J t A * V_J t B) • W_J t), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun t _ => by split_ifs with h <;> [rfl; (rw [hS_kill A hA t h, zero_mul, zero_smul])])
  have hd_cases : d = 3 ∨ (d = 1 ∨ d = 2) := by omega
  rcases hd_cases with hd3 | hd12
  · have hS6 : finrank K S_act = 6 := by
      have hle := Submodule.finrank_mono (Submodule.map_subtype_le A₀ mapU.ker)
      change finrank K S_act ≤ finrank K A₀ at hle; omega
    have hS_eq : S_act = A₀ := Submodule.eq_of_le_of_finrank_eq (Submodule.map_subtype_le _ _) (by omega)
    let L2 : Matrix (Fin 3) (Fin 2) K := Matrix.of fun r j => if r.1 = j.1 then 1 else 0
    let R2 : Matrix (Fin 2) (Fin 3) K := L2.transpose
    have hRL : R2 * L2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R2, L2, Matrix.mul_apply, Fin.sum_univ_three]
    have hB_in_A0 : ∀ B : Matrix (Fin 3) (Fin 2) K, B * R2 ∈ S_act := fun B => by
      rw [hS_eq]; ext r; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, L2, R2, e₂, Fin.sum_univ_three, Fin.sum_univ_two]
    have hA_in_B' : ∀ A : Matrix (Fin 2) (Fin 3) K, L2 * A ∈ B' := fun A => by
      ext c; change (e₂ ᵥ* (L2 * A)) c = 0; simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, L2, e₂, Fin.sum_univ_three, Fin.sum_univ_two]
    let aL : Fin 9 ⊕ Fin d → (Matrix (Fin 2) (Fin 3) K →ₗ[K] K) := fun m => match m with
      | .inl i => (bG i).comp (mulLeftLinearMap (Fin 3) K L2) | .inr s => (V_O s).comp (mulLeftLinearMap (Fin 3) K L2)
    let bL : Fin 9 ⊕ Fin d → (Matrix (Fin 3) (Fin 2) K →ₗ[K] K) := fun m => match m with
      | .inl i => (aG i).comp (mulRightLinearMap (Fin 3) K R2) | .inr s => (U_O s).comp (mulRightLinearMap (Fin 3) K R2)
    choose U233 hU233 using fun m => (exists_unique_trace_representation (aL m)).exists
    choose V233 hV233 using fun m => (exists_unique_trace_representation (bL m)).exists
    let alg233 : ExactAlgorithm K (Fin 3) (Fin 2) (Fin 3) (Fin 9 ⊕ Fin d) := {
      U := U233, V := V233, W := fun m => match m with | .inl i => vecMulVec (pG i) (qG i) | .inr s => W_O s
      exact_formula := fun A B => by
        change B * A = ∑ m, (trace (U233 m * A) * trace (V233 m * B)) • _
        rw [show B * A = (B * R2) * (L2 * A) from by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R2 L2 A, hRL, Matrix.one_mul],
          hform_S (B * R2) (hB_in_A0 B) (L2 * A) (hA_in_B' A), Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl (fun k _ => ?_)
        · rw [Matrix.trace_mul_comm (U233 (.inl k)) A, ← hU233 (.inl k) A,
            Matrix.trace_mul_comm (V233 (.inl k)) B, ← hV233 (.inl k) B, mul_comm]; rfl
        · rw [Matrix.trace_mul_comm (U233 (.inr k)) A, ← hU233 (.inr k) A,
            Matrix.trace_mul_comm (V233 (.inr k)) B, ← hV233 (.inr k) B, mul_comm]; rfl }
    have hb := alg233.length_bound_three_by_two (by decide) (by decide) (by decide)
    simp only [Fintype.card_sum, Fintype.card_fin, hd3] at hb; omega
  · obtain ⟨hinjM, hle_M, hzero_sl⟩ := zero_slack_outside_cols_in_A_w64 S_act B' hS_col2 hB'_01
      (fun B hB c => by simpa [Matrix.vecMul, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply] using congrFun hB c)
      aG bG pG qG U_O V_O W_O hform_S
    let enc := encW64 d
    let aM : Fin (9 + d * 3) → Matrix (Fin 3) (Fin 3) K →ₗ[K] K := fun m =>
      match enc.symm m with | .inl i => aG i | .inr ⟨s, _⟩ => U_O s
    let qM : Fin (9 + d * 3) → (Fin 3 → K) := fun m =>
      match enc.symm m with | .inl i => qG i | .inr ⟨_, j⟩ => Pi.single j 1
    have hS_dim : finrank K S_act = 3 + d := by omega
    have hO_res := hzero_sl (by omega) (by omega)
    let s0 : Fin d := ⟨0, by omega⟩
    obtain ⟨v0, _, hv0_ne, _, _, hcol0⟩ := hO_res s0
    have hVO_common : ∀ s : Fin d, ∃ b_s : Fin 3 → K, b_s ≠ 0 ∧
        ∀ (k : Fin 2) (c : Fin 3), V_O s (Matrix.single ⟨k.1, by omega⟩ c 1) = v0 k * b_s c := fun s => by
      obtain ⟨vs, bs, hvs_ne, hbs_ne, hVOs, hcols⟩ := hO_res s
      obtain ⟨lam, hlam_ne, hvs_eq⟩ := two_vec2_spans_mat32_contradict_w64 S_act (by omega) v0 vs hv0_ne hvs_ne hcol0 hcols
      exact ⟨lam • bs, fun h0 => hbs_ne (by simpa [hlam_ne] using h0), fun k c => by rw [hVOs k c, hvs_eq]; simp [smul_eq_mul]; ring⟩
    choose b_s hb_ne hV_O_eq using hVO_common
    have hmat_in_S : ∀ u : Fin 3 → K, matTwoColsW64 u v0 ∈ S_act := fun u => by
      obtain ⟨A, hA_mem, hA_eq⟩ := hcol0 u
      have hAe : A = matTwoColsW64 u v0 := Matrix.ext fun r c => by
        fin_cases c
        · exact hA_eq r 0
        · exact hA_eq r 1
        · simpa [Matrix.mulVec, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply, matTwoColsW64] using
            congrFun (hS_col2 A hA_mem) r
      rwa [← hAe]
    obtain ⟨v₁, hv₁⟩ := exists_dotProduct_eq_one v0 hv0_ne
    have hv₁' : v0 ⬝ᵥ v₁ = 1 := by rw [dotProduct_comm]; exact hv₁
    let v_hat : Fin 2 → K := ![-v0 1, v0 0]
    have hv_hat_dot : v0 ⬝ᵥ v_hat = 0 := by simp [dotProduct, v_hat, Fin.sum_univ_two]; ring
    let f_mat : (Fin 3 → K) →ₗ[K] S_act := {
      toFun := fun u => ⟨matTwoColsW64 u v0, hmat_in_S u⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.ext fun r c => by fin_cases c <;> simp [matTwoColsW64, add_mul])
      map_smul' := fun _ _ => Subtype.ext (Matrix.ext fun r c => by fin_cases c <;> simp [matTwoColsW64, smul_eq_mul, mul_assoc]) }
    have hf_inj : Function.Injective f_mat := fun u₁ u₂ heq => by
      have h1 := congrArg (fun x : S_act => x.1) heq
      ext r; have h0 := congrFun (congrFun h1 r) 0; have h1' := congrFun (congrFun h1 r) 1
      simp only [f_mat, LinearMap.coe_mk, AddHom.coe_mk, matTwoColsW64, Matrix.of_apply] at h0 h1'
      by_cases hz : v0 0 = 0
      · exact mul_right_cancel₀ (fun h => hv0_ne (by ext k; fin_cases k <;> assumption)) h1'
      · exact mul_right_cancel₀ hz h0
    let colHat : S_act →ₗ[K] (Fin 3 → K) := {
      toFun := fun A r => A.1 r 0 * v_hat 0 + A.1 r 1 * v_hat 1
      map_add' := fun _ _ => by ext r; simp [Matrix.add_apply]; ring
      map_smul' := fun _ _ => by ext r; simp [Matrix.smul_apply, smul_eq_mul]; ring }
    have hker_hat : colHat.ker = f_mat.range := by
      apply le_antisymm
      · intro A hA
        choose u hU using fun r : Fin 3 => (by
          have hr0 : A.1 r 0 * (-v0 1) + A.1 r 1 * v0 0 = 0 := congrFun hA r
          by_cases hv00 : v0 0 = 0
          · have hv01 : v0 1 ≠ 0 := fun h => hv0_ne (by ext k; fin_cases k <;> assumption)
            have hA0 : A.1 r 0 = 0 := by rw [hv00, mul_zero, add_zero] at hr0; exact (mul_eq_zero.mp hr0).resolve_right (neg_ne_zero.mpr hv01)
            exact ⟨A.1 r 1 * (v0 1)⁻¹, by rw [hv00, mul_zero, hA0], by rw [mul_assoc, inv_mul_cancel₀ hv01, mul_one]⟩
          · refine ⟨A.1 r 0 * (v0 0)⁻¹, by rw [mul_assoc, inv_mul_cancel₀ hv00, mul_one], ?_⟩
            have h1 : A.1 r 1 * v0 0 = A.1 r 0 * v0 1 := by
              calc A.1 r 1 * v0 0 = -(A.1 r 0 * (-v0 1)) := eq_neg_of_add_eq_zero_right hr0
                _ = A.1 r 0 * v0 1 := by ring
            calc A.1 r 1 = (A.1 r 1 * v0 0) * (v0 0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hv00, mul_one]
              _ = (A.1 r 0 * (v0 0)⁻¹) * v0 1 := by rw [h1]; ring :
          ∃ u_r : K, A.1 r 0 = u_r * v0 0 ∧ A.1 r 1 = u_r * v0 1)
        refine ⟨u, Subtype.ext (Matrix.ext fun r c => by
          fin_cases c
          · exact (hU r).1.symm
          · exact (hU r).2.symm
          · simpa [Matrix.mulVec, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply, matTwoColsW64, f_mat] using (congrFun (hS_col2 A.1 A.2) r).symm)⟩
      · rintro _ ⟨u, rfl⟩; ext r; change (matTwoColsW64 u v0) r 0 * v_hat 0 + (matTwoColsW64 u v0) r 1 * v_hat 1 = 0
        simp [matTwoColsW64, v_hat]; ring
    have hrng_hat_dim : finrank K colHat.range = d := by
      have hhd := colHat.finrank_range_add_finrank_ker
      rw [hker_hat, LinearMap.finrank_range_of_inj hf_inj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hS_dim] at hhd; omega
    let bHat := Module.finBasisOfFinrankEq K colHat.range hrng_hat_dim
    let M_star : Fin d → Matrix (Fin 3) (Fin 3) K := fun m => (Classical.choose (bHat m).2).1
    have hM_star_mem : ∀ m : Fin d, M_star m ∈ S_act := fun m => (Classical.choose (bHat m).2).2
    have hM_star_eq : ∀ m : Fin d, colHat (Classical.choose (bHat m).2) = (bHat m).1 := fun m => Classical.choose_spec (bHat m).2
    let B'' : Submodule K (Matrix (Fin 3) (Fin 3) K) := B' ⊓ ⨅ s : Fin d, (V_O s).ker
    have hmat_in_B' : ∀ w b, matTwoRowsW64 w b ∈ B' := fun w b => by
      ext c; change (e₂ ᵥ* vecMulVec ![w 0, w 1, 0] b) c = 0; simp [Matrix.vecMul, dotProduct, e₂, vecMulVec, Fin.sum_univ_three]
    have hVO_mat : ∀ s w b, V_O s (matTwoRowsW64 w b) = (v0 ⬝ᵥ w) * (b_s s ⬝ᵥ b) := fun s w b => by
      have hdec : matTwoRowsW64 w b = ∑ k : Fin 2, ∑ c : Fin 3, (w k * b c) • Matrix.single (⟨k.1, by omega⟩ : Fin 3) c 1 := by
        ext r c; fin_cases r <;> simp [matTwoRowsW64, vecMulVec, Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
      rw [hdec]; simp only [map_sum, map_smul, smul_eq_mul, hV_O_eq s]
      rw [dotProduct, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ => by ring))
    have hhat_B'' : ∀ b, matTwoRowsW64 v_hat b ∈ B'' := fun b =>
      ⟨hmat_in_B' v_hat b, (Submodule.mem_iInf _).mpr fun s => by simp [hVO_mat, hv_hat_dot]⟩
    have hv1_B'' : ∀ b, (∀ s, b_s s ⬝ᵥ b = 0) → matTwoRowsW64 v₁ b ∈ B'' := fun b hb =>
      ⟨hmat_in_B' v₁ b, (Submodule.mem_iInf _).mpr fun s => by simp [hVO_mat, hb s]⟩
    let Ev_B := evBMapW64 S_act B''
    let factor_G : (Fin 9 → K) →ₗ[K] (B'' →ₗ[K] (Fin 3 → K)) := {
      toFun := fun x => {
        toFun := fun B => ∑ i : Fin 9, (bG i B.1 * x i) • pG i
        map_add' := fun _ _ => by simp [map_add, add_mul, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp only [Submodule.coe_smul, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]; refine Finset.sum_congr rfl fun i _ => by congr 1; ring }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by dsimp; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring }
    let Φ_G : (Fin 3 → S_act) →ₗ[K] (Fin 9 → K) := u3RowEvalMapW64 S_act aG qG
    have hEv_factor : Ev_B = factor_G.comp Φ_G := LinearMap.ext fun A_tup => LinearMap.ext fun B => funext fun r => by
      change (∑ j : Fin 3, ((A_tup j).1 * B.1) r j) = (∑ i : Fin 9, (bG i B.1 * Φ_G A_tup i) • pG i) r
      have hform_B'' : ∀ A ∈ S_act, ∀ B ∈ B'', A * B = ∑ i : Fin 9, (aG i A * bG i B) • vecMulVec (pG i) (qG i) := fun A hA B hB => by
        have hO0 : (∑ s : Fin d, (U_O s A * V_O s B) • W_O s) = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [(Submodule.mem_iInf _).mp hB.2 s, mul_zero, zero_smul]
        rw [hform_S A hA B hB.1, hO0, add_zero]
      exact congrFun (u3_eval_identity_w64 S_act B'' aG bG pG qG hform_B'' A_tup B.2) r
    have hEv_le9 : finrank K Ev_B.range ≤ 9 := by
      rw [hEv_factor]
      have hle_rg : (factor_G.comp Φ_G).range ≤ factor_G.range := by rintro _ ⟨x, rfl⟩; exact ⟨Φ_G x, rfl⟩
      exact (Submodule.finrank_mono hle_rg).trans (factor_G.finrank_range_le.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
    have hM_li : LinearIndependent K (fun m : Fin d => (M_star m *ᵥ ![v_hat 0, v_hat 1, 0])) := by
      have hEq : (fun m : Fin d => (M_star m *ᵥ ![v_hat 0, v_hat 1, 0])) = fun m : Fin d => (bHat m).1 := by
        ext m row; rw [← hM_star_eq m]
        have hM2 : M_star m row 2 = 0 := by
          simpa [Matrix.mulVec, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply] using congrFun (hS_col2 (M_star m) (hM_star_mem m)) row
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM2]; rfl
      rw [hEq]; exact bHat.linearIndependent.map' colHat.range.subtype (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
    have h_two_dim_orth : ∀ b_ref : Fin 3 → K, b_ref ≠ 0 → (∀ k ∈ coordinateOrthogonal (Submodule.span K {b_ref}),
        matTwoRowsW64 v₁ k ∈ B'') → 6 + 3 * d ≤ finrank K Ev_B.range := fun b_ref hbr hb_mem => by
      let K_b : Submodule K (Fin 3 → K) := coordinateOrthogonal (Submodule.span K {b_ref})
      have hKb_dim : finrank K K_b = 2 := by rw [finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton hbr]
      let bK := Module.finBasisOfFinrankEq K K_b hKb_dim
      have hli_bK : LinearIndependent K ![(bK 0).1, (bK 1).1] := by
        convert bK.linearIndependent.map' K_b.subtype (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype K_b))
        ext k; fin_cases k <;> rfl
      obtain ⟨U_K, hU0, hU1⟩ := exists_unit_cols_from_pair_w62 (bK 0).1 (bK 1).1 hli_bK
      let zK : Fin 2 → (Fin 3 → K) := fun k c => (↑(U_K⁻¹) : Matrix (Fin 3) (Fin 3) K) ⟨k.1, by omega⟩ c
      have hzK_dot : ∀ k k' : Fin 2, (bK k).1 ⬝ᵥ zK k' = if k = k' then 1 else 0 := fun k k' => by
        have hij := congrFun (congrFun (Units.inv_mul U_K) ⟨k'.1, by omega⟩) ⟨k.1, by omega⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at hij
        have hcol : ∀ m : Fin 3, (↑U_K : Matrix (Fin 3) (Fin 3) K) m ⟨k.1, by omega⟩ = (bK k).1 m := fun m => by
          fin_cases k <;> [exact congrFun hU0 m; exact congrFun hU1 m]
        calc (bK k).1 ⬝ᵥ zK k' = ∑ m : Fin 3, zK k' m * (bK k).1 m := dotProduct_comm _ _
          _ = ∑ m : Fin 3, (↑(U_K⁻¹) : Matrix (Fin 3) (Fin 3) K) ⟨k'.1, by omega⟩ m * (↑U_K : Matrix (Fin 3) (Fin 3) K) m ⟨k.1, by omega⟩ :=
            Finset.sum_congr rfl (fun m _ => by simp [zK, hcol m])
          _ = if k = k' then 1 else 0 := by convert hij using 2; simp [Fin.ext_iff, eq_comm]
      exact evB_block_triangular_li_w64 S_act B'' hS_col2 v0 v₁ v_hat hv₁' hv_hat_dot hhat_B''
        f_mat (fun _ => rfl) M_star hM_star_mem hM_li (fun k => (bK k).1) zK (fun k => hb_mem _ (bK k).2) hzK_dot
    by_cases hcol_bs : ∃ (h2 : d = 2) (c : K), b_s ⟨1, by omega⟩ = c • b_s s0
    · obtain ⟨_, _, hbeq⟩ := hcol_bs
      have h12 := h_two_dim_orth (b_s s0) (hb_ne s0) fun w hw => hv1_B'' w fun s => by
        have hdot0 : b_s s0 ⬝ᵥ w = 0 := hw (b_s s0) (Submodule.subset_span (Set.mem_singleton _))
        have hs01 : s = s0 ∨ s = ⟨1, by omega⟩ := by
          have hs_cases : s.1 = 0 ∨ s.1 = 1 := by omega
          rcases hs_cases with hs0 | hs1
          · exact Or.inl (Fin.ext hs0)
          · exact Or.inr (Fin.ext hs1)
        rcases hs01 with rfl | rfl <;> [exact hdot0; rw [hbeq, smul_dotProduct, smul_eq_mul, hdot0, mul_zero]]
      omega
    · have h9 : 9 ≤ finrank K Ev_B.range := by
        rcases hd12 with hd1 | hd2
        · have hge := h_two_dim_orth (b_s s0) (hb_ne s0) fun w hw => hv1_B'' w fun s => by
            have hs0 : s = s0 := Fin.ext (by omega); rw [hs0]; exact hw (b_s s0) (Submodule.subset_span (Set.mem_singleton _))
          omega
        · let s1 : Fin d := ⟨1, by omega⟩
          let K_b : Submodule K (Fin 3 → K) := coordinateOrthogonal (Submodule.span K {b_s s0, b_s s1})
          have hli_01 : LinearIndependent K ![b_s s0, b_s s1] := by
            rw [Fintype.linearIndependent_iff]; intro f hf
            have hf1 : f 1 = 0 := by
              by_contra h1; apply hcol_bs ⟨hd2, -(f 1)⁻¹ * f 0, ?_⟩
              ext k; have hk := congrFun hf k; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
              calc b_s s1 k = (f 1)⁻¹ * (f 1 * b_s s1 k) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
                _ = (f 1)⁻¹ * (-(f 0 * b_s s0 k)) := by rw [eq_neg_of_add_eq_zero_right hk]
                _ = (-(f 1)⁻¹ * f 0) * b_s s0 k := by ring
            rw [Fin.sum_univ_two, hf1, zero_smul, add_zero] at hf
            have hf0 : f 0 = 0 := by by_contra h0; exact hb_ne s0 ((smul_eq_zero.mp hf).resolve_left h0)
            intro i; fin_cases i <;> [exact hf0; exact hf1]
          have hKb_dim : finrank K K_b = 1 := by
            rw [finrank_coordinateOrthogonal, Fintype.card_fin,
              show finrank K (Submodule.span K ({b_s s0, b_s s1} : Set (Fin 3 → K))) = 2 from by
                rw [show ({b_s s0, b_s s1} : Set (Fin 3 → K)) = Set.range ![b_s s0, b_s s1] from by ext x; simp [or_comm], finrank_span_eq_card hli_01, Fintype.card_fin]]
          obtain ⟨b₀, hb₀_mem, hb₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
            (show K_b ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hKb_dim; omega)
          obtain ⟨z₀, hz₀⟩ := exists_dotProduct_eq_one b₀ hb₀_ne
          have hb₀_B'' : matTwoRowsW64 v₁ b₀ ∈ B'' := hv1_B'' _ fun s => by
            have hs_cases : s.1 = 0 ∨ s.1 = 1 := by omega
            rcases hs_cases with hs0 | hs1
            · rw [show s = s0 from Fin.ext hs0]; exact hb₀_mem (b_s s0) (Submodule.subset_span (Set.mem_insert _ _))
            · rw [show s = s1 from Fin.ext hs1]; exact hb₀_mem (b_s s1) (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          have hge := evB_block_triangular_li_w64 S_act B'' hS_col2 v0 v₁ v_hat hv₁' hv_hat_dot hhat_B'' f_mat (fun _ => rfl) M_star hM_star_mem hM_li ![b₀] ![z₀]
            (fun k => by fin_cases k; exact hb₀_B'') (fun k k' => by fin_cases k; fin_cases k'; simpa [dotProduct_comm] using hz₀)
          change 3 * 1 + 3 * d ≤ finrank K Ev_B.range at hge; omega
      have hEv_eq9 : finrank K Ev_B.range = 9 := by omega
      have hfactor_inj : Function.Injective factor_G := by
        have hcomp_dim : finrank K (factor_G.comp Φ_G).range = 9 := by rw [← hEv_factor]; exact hEv_eq9
        have hfr9 : finrank K factor_G.range = 9 := by
          have h1 := Submodule.finrank_mono (show (factor_G.comp Φ_G).range ≤ factor_G.range from by rintro _ ⟨x, rfl⟩; exact ⟨Φ_G x, rfl⟩)
          have h2 : finrank K factor_G.range ≤ 9 := factor_G.finrank_range_le.trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
          omega
        have hk := factor_G.finrank_range_add_finrank_ker; rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hfr9] at hk
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
      let z_map : (Fin 3 → K) →ₗ[K] (Fin 3 → S_act) :=
        { toFun := fun u j => b_s s0 j • f_mat u, map_add' := fun _ _ => by ext j r c; simp [map_add, smul_add],
          map_smul' := fun r u => by ext j r' c'; simp [map_smul, smul_comm r (b_s s0 j)] }
      have hZ_inj : Function.Injective z_map := fun u₁ u₂ heq => by
        obtain ⟨j₀, hj₀⟩ : ∃ j₀, b_s s0 j₀ ≠ 0 := by by_contra! h0; exact hb_ne s0 (funext h0)
        exact hf_inj (smul_right_injective S_act hj₀ (congrFun heq j₀))
      have hZ_kill_G : ∀ u, Φ_G (z_map u) = 0 := fun u => hfactor_inj (by
        rw [← LinearMap.comp_apply, ← hEv_factor, map_zero]; refine LinearMap.ext fun B => by
          ext row; change (∑ j : Fin 3, ((b_s s0 j • (f_mat u).1) * B.1) row j) = 0
          have hB' : e₂ ᵥ* B.1 = 0 := B.2.1
          have hVO_sum : (∑ j : Fin 3, b_s s0 j * (v0 0 * B.1 0 j + v0 1 * B.1 1 j)) = 0 := by
            have hB0 : V_O s0 B.1 = 0 := (Submodule.mem_iInf _).mp B.2.2 s0
            have hdec : B.1 = ∑ k : Fin 2, ∑ c : Fin 3, B.1 ⟨k.1, by omega⟩ c • Matrix.single (⟨k.1, by omega⟩ : Fin 3) c 1 := by
              ext r c; have hB2' : B.1 2 c = 0 := by simpa [Matrix.vecMul, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply] using congrFun hB' c
              fin_cases r <;> simp [hB2', Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
            have h0' := hB0; conv at h0' => lhs; rw [hdec]
            simp only [map_sum, map_smul, smul_eq_mul, hV_O_eq s0] at h0'
            rw [← h0', Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by simp [Fin.sum_univ_two]; ring
          have hterm : ∀ j : Fin 3, ((b_s s0 j • (f_mat u).1) * B.1) row j = u row * (b_s s0 j * (v0 0 * B.1 0 j + v0 1 * B.1 1 j)) := fun j => by
            have hB2' : B.1 2 j = 0 := by simpa [Matrix.vecMul, dotProduct, e₂, Fin.sum_univ_three, Pi.single_apply] using congrFun hB' j
            simp only [Matrix.smul_apply, smul_eq_mul, f_mat, LinearMap.coe_mk, AddHom.coe_mk, matTwoColsW64, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, hB2']; simp; ring
          simp_rw [hterm, ← Finset.mul_sum, hVO_sum, mul_zero])
      let ψ_O : (Fin 3 → K) →ₗ[K] (Fin d → K) := {
        toFun := fun u s => U_O s (matTwoColsW64 u v0)
        map_add' := fun u₁ u₂ => by ext s; simp [show matTwoColsW64 (u₁ + u₂) v0 = matTwoColsW64 u₁ v0 + matTwoColsW64 u₂ v0 from Matrix.ext fun r c => by fin_cases c <;> simp [matTwoColsW64, add_mul], map_add]
        map_smul' := fun r u => by ext s; simp [show matTwoColsW64 (r • u) v0 = r • matTwoColsW64 u v0 from Matrix.ext fun r' c => by fin_cases c <;> simp [matTwoColsW64, smul_eq_mul, mul_assoc], map_smul] }
      have hψ_inj : Function.Injective ψ_O := fun u₁ u₂ heq => by
        have h0 : ψ_O (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
        have hM0 : u3RowEvalMapW64 S_act aM qM (z_map (u₁ - u₂)) = 0 := by
          ext m; obtain ⟨x, rfl⟩ := enc.surjective m; rcases x with i | ⟨s, j⟩
          · have hzi := congrFun (hZ_kill_G (u₁ - u₂)) i; simpa [u3RowEvalMapW64, Φ_G, aM, qM] using hzi
          · simp only [u3RowEvalMapW64, LinearMap.coe_mk, AddHom.coe_mk, aM, qM, Equiv.symm_apply_apply,
              Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
            change U_O s (b_s s0 j • f_mat (u₁ - u₂)).1 = 0
            have hUs : U_O s (matTwoColsW64 (u₁ - u₂) v0) = 0 := congrFun h0 s
            rw [Submodule.coe_smul, map_smul, smul_eq_mul, show (f_mat (u₁ - u₂)).1 = matTwoColsW64 (u₁ - u₂) v0 from rfl, hUs, mul_zero]
        have hM_sub : u3RowEvalMapW64 S_act aM qM (z_map u₁) = u3RowEvalMapW64 S_act aM qM (z_map u₂) :=
          sub_eq_zero.mp (by rw [← map_sub, ← map_sub]; exact hM0)
        have hzeq := hinjM hM_sub
        exact sub_eq_zero.mp (hZ_inj (by rw [map_sub, hzeq, sub_self, map_zero]))
      have h3_le_d := LinearMap.finrank_le_finrank_of_injective hψ_inj
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at h3_le_d; omega
end Thm59OneTwoThreeAuxW64
end MMRank.ExactAlgorithm
