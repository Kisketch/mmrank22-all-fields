import Cap.W64Thm595DoublePlane

set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
universe uK
section RrefFiberLockW64
variable {K : Type uK} [Field K]
/-- Given a `d`-dimensional subspace `U_sub ≤ (J → K)`, extracts RREF pivot indices
    `piv : Fin d → J` and a dual basis `c : Fin d → U_sub` (`(c p).1 (piv q) = δ_{p,q}`). -/
lemma rref_pivot_basis_w64 {J : Type*} [Fintype J] (U_sub : Submodule K (J → K)) :
    ∀ (d : ℕ), finrank K U_sub = d →
      ∃ (piv : Fin d → J) (c : Fin d → U_sub),
        Function.Injective piv ∧ LinearIndependent K c ∧
        ∀ p q : Fin d, (c p).1 (piv q) = if p = q then 1 else 0 := by
  intro d; revert U_sub
  induction d with
  | zero => intro _ _; exact ⟨Fin.elim0, Fin.elim0, fun p => Fin.elim0 p, linearIndependent_empty_type, fun p => Fin.elim0 p⟩
  | succ d ih =>
    intro U_sub hdim
    have hne : U_sub ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hdim; omega
    obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : J, f₀ p₀ ≠ 0 := by by_contra! h0; exact hf₀_ne (funext h0)
    let f₁ : U_sub := (f₀ p₀)⁻¹ • ⟨f₀, hf₀_mem⟩
    have hf₁_p0 : f₁.1 p₀ = 1 := by simp [f₁, inv_mul_cancel₀ hp₀]
    let ev : U_sub →ₗ[K] K := { toFun := fun f => f.1 p₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hev_surj : Function.Surjective ev := fun r => ⟨r • f₁, by change r * f₁.1 p₀ = r; rw [hf₁_p0, mul_one]⟩
    have hev_dim := ev.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, finrank_self, hdim] at hev_dim
    let U' : Submodule K (J → K) := ev.ker.map U_sub.subtype
    obtain ⟨piv', c', hpiv'_inj, _, hc'_delta⟩ := ih U' (by rw [U_sub.finrank_map_subtype_eq ev.ker]; omega)
    choose c_sub hc_sub_ker hc_sub_eq using fun q : Fin d => (c' q).2
    have hc_up_p0 : ∀ q : Fin d, (c_sub q).1 p₀ = 0 := fun q => hc_sub_ker q
    have hc_up_delta : ∀ p q : Fin d, (c_sub p).1 (piv' q) = if p = q then 1 else 0 := fun p q => by
      change (U_sub.subtype (c_sub p)) (piv' q) = _; rw [hc_sub_eq p]; exact hc'_delta p q
    let c₀ : U_sub := f₁ - ∑ q : Fin d, f₁.1 (piv' q) • c_sub q
    have hc₀_p0 : c₀.1 p₀ = 1 := by
      simp [c₀, Submodule.coe_sum, Finset.sum_apply, hf₁_p0, hc_up_p0]
    have hc₀_piv : ∀ q : Fin d, c₀.1 (piv' q) = 0 := fun q => by
      simp only [c₀, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hc_up_delta]
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr; simp [hr]
      · intro hm; exact False.elim (hm (Finset.mem_univ q))
    let piv : Fin (d + 1) → J := Fin.cons p₀ piv'
    let c : Fin (d + 1) → U_sub := Fin.cons c₀ c_sub
    have hdelta : ∀ p q : Fin (d + 1), (c p).1 (piv q) = if p = q then 1 else 0 := fun p q => by
      refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q
      · simp [c, piv, hc₀_p0]
      · simp [c, piv, hc₀_piv q', eq_comm, Fin.succ_ne_zero]
      · simp [c, piv, hc_up_p0 p', Fin.succ_ne_zero]
      · simp [c, piv, hc_up_delta p' q']
    refine ⟨piv, c, fun q₁ q₂ heq => ?_, ?_, hdelta⟩
    · by_contra hne
      have h1 := hdelta q₁ q₁; have h2 := hdelta q₁ q₂
      rw [if_pos rfl] at h1; rw [if_neg hne, ← heq, h1] at h2; exact one_ne_zero h2
    · rw [Fintype.linearIndependent_iff]; intro coef hsum q
      have hq := congrArg (fun x : U_sub => x.1 (piv q)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply, hdelta] at hq
      rw [Finset.sum_eq_single q] at hq
      · simpa using hq
      · intro p _ hp; simp [hp]
      · intro hm; exact False.elim (hm (Finset.mem_univ q))

lemma span_W_dim_le_sub_rels_w64 {J : Type*} [Fintype J] (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (S_idx : Finset J) {k : ℕ} (p_rel : Fin k → J) (hp_mem : ∀ r, p_rel r ∈ S_idx)
    (w_rel : Fin k → (J → K)) (hw_sum : ∀ r, (∑ t : J, w_rel r t • W_J t) = 0)
    (hw_supp : ∀ r t, w_rel r t ≠ 0 → t ∈ S_idx)
    (hw_piv : ∀ r s, w_rel r (p_rel s) = if r = s then 1 else 0) :
    finrank K (Submodule.span K (Set.range (fun t : S_idx => W_J t.1))) ≤ S_idx.card - k := by
  let Φ_S : (S_idx → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun x => ∑ t : S_idx, x t • W_J t.1, map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib],
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  have hS_rng : Φ_S.range = Submodule.span K (Set.range (fun t : S_idx => W_J t.1)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩; refine ⟨fun s => if s = t then (1 : K) else 0, ?_⟩
      change (∑ s : S_idx, (if s = t then (1 : K) else 0) • W_J s.1) = W_J t.1; rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [hst]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  let wK : Fin k → Φ_S.ker := fun r =>
    ⟨fun t => w_rel r t.1, by
      rw [LinearMap.mem_ker]; change (∑ t : S_idx, w_rel r t.1 • W_J t.1) = 0
      have hs1 : (∑ t : S_idx, w_rel r t.1 • W_J t.1) = ∑ t ∈ S_idx, w_rel r t • W_J t :=
        Finset.sum_bij (fun t _ => t.1) (fun t _ => t.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have h0 : (∑ t ∈ Finset.univ.filter (fun t : J => t ∉ S_idx), w_rel r t • W_J t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hz : w_rel r t = 0 := by by_contra hnz; exact (Finset.mem_filter.mp ht).2 (hw_supp r t hnz)
          rw [hz, zero_smul]
      have hh := hw_sum r
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : J => t ∈ S_idx),
        h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter] at hh
      exact hs1.trans hh⟩
  have hli : LinearIndependent K wK := by
    rw [Fintype.linearIndependent_iff]; intro coef hsum s
    have hs := congrArg (fun x : Φ_S.ker => x.1 ⟨p_rel s, hp_mem s⟩) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single s] at hs
    · simpa [wK, hw_piv s s] using hs
    · intro r _ hr; simp [wK, hw_piv r s, hr]
    · intro hm; exact False.elim (hm (Finset.mem_univ s))
  have hk_le : k ≤ finrank K Φ_S.ker := by simpa using hli.fintype_card_le_finrank
  have hd := Φ_S.finrank_range_add_finrank_ker
  rw [hS_rng, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hd; omega
lemma lemma59_5a_rref_fiber_lock_w64 {J : Type*} [Fintype J]
    (A_c : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hAc3 : finrank K A_c = 3)
    (U_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (v_J : J → Fin 3 → K) (hv_nz : ∀ t, v_J t ≠ 0)
    (hker3 : finrank K (Fintype.linearCombination K W_J).ker = 3)
    (hU_inj : Function.Injective (fun (A : A_c) (t : J) => U_J t A.1))
    (hrel_Ac : ∀ A ∈ A_c, ∀ b : Fin 3 → K, (∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t) = 0) :
    ∃ (piv : Fin 3 → J) (A_b : Fin 3 → A_c) (G_p : Fin 3 → Finset J) (J_zero : Finset J),
      Function.Injective piv ∧ LinearIndependent K A_b ∧ (∀ p q : Fin 3, piv q ∈ G_p p ↔ q = p) ∧
      (∀ p t, t ∈ G_p p ↔ U_J t (A_b p).1 ≠ 0) ∧ (∀ t, t ∈ J_zero ↔ ∀ A ∈ A_c, U_J t A = 0) ∧
      (∀ t, t ∈ J_zero ↔ ∀ p : Fin 3, t ∉ G_p p) ∧
      (∀ p, ∃ w : J → K, (∑ t : J, w t • W_J t) = 0 ∧ (∀ q, w (piv q) = if q = p then 1 else 0) ∧ (∀ t, w t ≠ 0 → t ∈ G_p p)) ∧
      (∀ p : Fin 3, ∀ t ∈ G_p p, ∃ lam : K, lam ≠ 0 ∧ v_J t = lam • v_J (piv p)) := by
  let Φ_W : (J → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K := Fintype.linearCombination K W_J
  let uMap : A_c →ₗ[K] (J → K) := { toFun := fun A t => U_J t A.1, map_add' := fun _ _ => by ext; simp [map_add], map_smul' := fun _ _ => by ext; simp [map_smul] }
  have hu_dim : finrank K uMap.range = 3 := by rw [LinearMap.finrank_range_of_inj hU_inj, hAc3]
  obtain ⟨piv, c_u, hpiv_inj, hc_li, hc_delta⟩ := rref_pivot_basis_w64 uMap.range 3 hu_dim
  choose A_b hA_b using fun p : Fin 3 => (c_u p).2
  have hAb_li : LinearIndependent K A_b := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    have h0 : (∑ p : Fin 3, f p • c_u p) = 0 := by
      apply Subtype.ext; ext t; have := congrArg (fun A : A_c => U_J t A.1) hf
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hA_b]
      change (∑ x : Fin 3, f x * U_J t (A_b x).1) = 0; simpa [map_sum, map_smul, smul_eq_mul] using this
    exact Fintype.linearIndependent_iff.mp hc_li f h0
  let G_p : Fin 3 → Finset J := fun p => Finset.univ.filter fun t => U_J t (A_b p).1 ≠ 0
  let J_zero : Finset J := Finset.univ.filter fun t => ∀ A ∈ A_c, U_J t A = 0
  have hAb_delta : ∀ p q : Fin 3, U_J (piv q) (A_b p).1 = if p = q then 1 else 0 := fun p q => by have h := hc_delta p q; rw [← hA_b p] at h; exact h
  have hw_ex : ∀ p, ∃ w : J → K, (∑ t : J, w t • W_J t) = 0 ∧
      (∀ q, w (piv q) = if q = p then 1 else 0) ∧ (∀ t, w t ≠ 0 → t ∈ G_p p) := fun p => by
    obtain ⟨b_p, hb_p⟩ := exists_dotProduct_eq_one (v_J (piv p)) (hv_nz (piv p))
    refine ⟨fun t => U_J t (A_b p).1 * (v_J t ⬝ᵥ b_p), hrel_Ac (A_b p).1 (A_b p).2 b_p, fun q => ?_, fun t ht => ?_⟩
    · dsimp only; rw [hAb_delta p q]; by_cases hpq : p = q
      · subst hpq; simpa [dotProduct_comm] using hb_p
      · rw [if_neg hpq, if_neg (Ne.symm hpq), zero_mul]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun h0 => ht (by dsimp only; rw [h0, zero_mul])⟩
  have hGp_lock : ∀ p : Fin 3, ∀ t ∈ G_p p, ∃ lam : K, lam ≠ 0 ∧ v_J t = lam • v_J (piv p) := fun p t ht => by
    have ht_nz : U_J t (A_b p).1 ≠ 0 := (Finset.mem_filter.mp ht).2
    let wK : Fin 3 → Φ_W.ker := fun q =>
    ⟨(Classical.choose (hw_ex q)), LinearMap.mem_ker.mpr (by simpa [Φ_W, Fintype.linearCombination_apply] using (Classical.choose_spec (hw_ex q)).1)⟩
    have hwK_li : LinearIndependent K wK := by
      rw [Fintype.linearIndependent_iff]; intro f hf q
      have hq := congrArg (fun x : Φ_W.ker => x.1 (piv q)) hf
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply] at hq
      rw [Finset.sum_eq_single q] at hq
      · simpa [wK, (Classical.choose_spec (hw_ex q)).2.1 q] using hq
      · intro r _ hr; simp [wK, (Classical.choose_spec (hw_ex r)).2.1 q, Ne.symm hr]
      · intro hm; exact False.elim (hm (Finset.mem_univ q))
    have hwK_span : Submodule.span K (Set.range wK) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hwK_li, Fintype.card_fin, hker3])
    let bW : Basis (Fin 3) K Φ_W.ker := Basis.mk hwK_li (le_of_eq hwK_span.symm)
    have horth_dot : ∀ b : Fin 3 → K, v_J (piv p) ⬝ᵥ b = 0 → v_J t ⬝ᵥ b = 0 := fun b hb => by
      let w_b : Φ_W.ker := ⟨fun s => U_J s (A_b p).1 * (v_J s ⬝ᵥ b),
        LinearMap.mem_ker.mpr (by simpa [Φ_W, Fintype.linearCombination_apply] using hrel_Ac (A_b p).1 (A_b p).2 b)⟩
      let f : Fin 3 → K := fun q => bW.repr w_b q
      have hf : ∑ q : Fin 3, f q • wK q = w_b := by
        have hs := bW.sum_repr w_b; convert hs using 1; refine Finset.sum_congr rfl fun q _ => ?_; rw [Basis.mk_apply hwK_li (le_of_eq hwK_span.symm) q]
      have hfq : ∀ q : Fin 3, f q = 0 := fun q => by
        have hq := congrArg (fun x : Φ_W.ker => x.1 (piv q)) hf
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
        rw [Finset.sum_eq_single q] at hq
        · simp only [wK, (Classical.choose_spec (hw_ex q)).2.1 q, ite_true, mul_one] at hq
          rw [hq]; change U_J (piv q) (A_b p).1 * (v_J (piv q) ⬝ᵥ b) = 0; rw [hAb_delta p q]
          by_cases hpq : p = q; subst hpq; rw [if_pos rfl, one_mul, hb]; rw [if_neg hpq, zero_mul]
        · intro r _ hr; simp [wK, (Classical.choose_spec (hw_ex r)).2.1 q, Ne.symm hr]
        · intro hm'; exact False.elim (hm' (Finset.mem_univ q))
      have hwb0 : w_b = 0 := by rw [← hf]; exact Finset.sum_eq_zero fun q _ => by rw [hfq q, zero_smul]
      exact (mul_eq_zero.mp (congrArg (fun x : Φ_W.ker => x.1 t) hwb0)).resolve_left ht_nz
    have hsp_le : Submodule.span K {v_J (piv p)} ≤ coordinateOrthogonal (coordinateOrthogonal (Submodule.span K {v_J (piv p)})) :=
      fun v hv w hw => by change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv
    have hsp : Submodule.span K {v_J (piv p)} = coordinateOrthogonal (coordinateOrthogonal (Submodule.span K {v_J (piv p)})) :=
      Submodule.eq_of_le_of_finrank_eq hsp_le
        (by rw [finrank_coordinateOrthogonal, finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton (hv_nz (piv p))])
    have hvt_mem : v_J t ∈ Submodule.span K {v_J (piv p)} := by
      rw [hsp]; intro b hb; change b ⬝ᵥ v_J t = 0; rw [dotProduct_comm]; exact horth_dot b (hb _ (Submodule.subset_span (Set.mem_singleton _)))
    obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hvt_mem
    exact ⟨lam, fun h0 => hv_nz t (by rw [← hlam, h0, zero_smul]), hlam.symm⟩
  have hJz_Gp : ∀ t, t ∈ J_zero ↔ ∀ p : Fin 3, t ∉ G_p p := fun t => by
    simp only [J_zero, G_p, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; constructor
    · intro h p; exact h (A_b p).1 (A_b p).2
    · intro h A hA
      have hAb_sp : Submodule.span K (Set.range A_b) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hAb_li, Fintype.card_fin, hAc3])
      let bAb : Basis (Fin 3) K A_c := Basis.mk hAb_li (le_of_eq hAb_sp.symm)
      have hA_eq : A = ∑ p : Fin 3, bAb.repr ⟨A, hA⟩ p • (A_b p).1 := by
        have h1 := congrArg Subtype.val (bAb.sum_repr ⟨A, hA⟩).symm
        change A = (∑ p : Fin 3, bAb.repr ⟨A, hA⟩ p • bAb p).1 at h1
        conv_lhs => rw [h1, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Submodule.coe_smul, Basis.mk_apply hAb_li (le_of_eq hAb_sp.symm)]
      rw [hA_eq, map_sum]; exact Finset.sum_eq_zero fun p _ => by rw [map_smul, smul_eq_mul, h p, mul_zero]
  exact ⟨piv, A_b, G_p, J_zero, hpiv_inj, hAb_li, fun p q => by simp [G_p, hAb_delta p q, eq_comm],
    fun p t => by simp [G_p], fun t => by simp [J_zero], hJz_Gp, hw_ex, hGp_lock⟩

/-- Builds the `3 × 3` matrix with rows `b₀`, `b₁`, and `0`. -/
def rowsB3W64 (b₀ b₁ : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun r c => match r.1 with | 0 => b₀ c | 1 => b₁ c | _ => 0
lemma rowsB3_add_w64 (b₀ b₁ b₀' b₁' : Fin 3 → K) :
    rowsB3W64 (b₀ + b₀') (b₁ + b₁') = rowsB3W64 b₀ b₁ + rowsB3W64 b₀' b₁' := by
  ext r c; fin_cases r <;> simp [rowsB3W64]
lemma rowsB3_smul_w64 (r : K) (b₀ b₁ : Fin 3 → K) :
    rowsB3W64 (r • b₀) (r • b₁) = r • rowsB3W64 b₀ b₁ := by
  ext a c; fin_cases a <;> simp [rowsB3W64]
lemma rowsB3_vecMul_e0_w64 (b₀ b₁ : Fin 3 → K) :
    Pi.single (0 : Fin 3) (1 : K) ᵥ* rowsB3W64 b₀ b₁ = b₀ := by
  ext c; simp [Matrix.vecMul, dotProduct, rowsB3W64, Fin.sum_univ_three]
lemma rowsB3_vecMul_e1_w64 (b₀ b₁ : Fin 3 → K) :
    Pi.single (1 : Fin 3) (1 : K) ᵥ* rowsB3W64 b₀ b₁ = b₁ := by
  ext c; simp [Matrix.vecMul, dotProduct, rowsB3W64, Fin.sum_univ_three]
/-- `K³ ⊗ bᵀ` = matrices whose rows all lie in `K b`. -/
def fixedRowSpaceW64 (b : Fin 3 → K) : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∃ u : Fin 3 → K, M = vecMulVec u b}
  zero_mem' := ⟨0, by ext r c; simp [vecMulVec]⟩
  add_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ + u₂, by ext r c; simp [vecMulVec, add_mul]⟩
  smul_mem' := by rintro r _ ⟨u, rfl⟩; exact ⟨r • u, by ext a c; simp [vecMulVec, smul_eq_mul, mul_assoc]⟩
lemma finrank_fixedRowSpace_w64 {b : Fin 3 → K} (hb : b ≠ 0) :
    finrank K (fixedRowSpaceW64 b) = 3 := by
  let f : (Fin 3 → K) →ₗ[K] fixedRowSpaceW64 b :=
    { toFun := fun u => ⟨vecMulVec u b, ⟨u, rfl⟩⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by ext r c; simp [vecMulVec, add_mul])
      map_smul' := fun r u => Subtype.ext (by ext a c; simp [vecMulVec, smul_eq_mul, mul_assoc]) }
  have hbij : Function.Bijective f :=
    ⟨fun u₁ u₂ heq => by
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hb; ext r
      exact mul_right_cancel₀ hc₀ (by simpa [f, vecMulVec] using congrFun (congrFun (congrArg Subtype.val heq) r) c₀),
     fun ⟨_, u, rfl⟩ => ⟨u, rfl⟩⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
lemma fixedRowSpace_inf_eq_bot_w64 {b₀ b₁ : Fin 3 → K} (hli : LinearIndependent K ![b₀, b₁]) :
    fixedRowSpaceW64 b₀ ⊓ fixedRowSpaceW64 b₁ = ⊥ := by
  rw [eq_bot_iff]; rintro M ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩; rw [Submodule.mem_bot]
  ext r c; have hr : u₀ r • b₀ - u₁ r • b₁ = 0 := by
    ext k; have he := congrFun (congrFun (hu₀.symm.trans hu₁) r) k
    simpa [vecMulVec, sub_eq_zero] using he
  have hz := Fintype.linearIndependent_iff.mp hli ![u₀ r, -u₁ r] (by
    simpa [Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using hr)
  have hu0r : u₀ r = 0 := by simpa using hz 0
  rw [hu₀]; simp [vecMulVec, hu0r]
lemma span_from_Be2_le_w64 {J : Type*} [Fintype J] (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (v_J : J → Fin 3 → K)
    (hBe2 : ∀ b u : Fin 3 → K, ∃ x : J → K, (∀ t, v_J t ⬝ᵥ b = 0 → x t = 0) ∧ (∑ t, x t • W_J t) = vecMulVec u b)
    (S_idx : Finset J) (b : Fin 3 → K) (hkill : ∀ t, t ∉ S_idx → v_J t ⬝ᵥ b = 0) :
    fixedRowSpaceW64 b ≤ Submodule.span K (Set.range (fun t : S_idx => W_J t.1)) := by
  rintro _ ⟨u, rfl⟩; obtain ⟨x, hx0, hsum⟩ := hBe2 b u; rw [← hsum]
  have h0_not : (∑ t ∈ Finset.univ.filter (fun t : J => t ∉ S_idx), x t • W_J t) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hx0 t (hkill t (Finset.mem_filter.mp ht).2), zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : J => t ∈ S_idx), h0_not, add_zero]
  exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, rfl⟩)
lemma one_jz_contradict_step1_w64 {J : Type*} [Fintype J] (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (G₀ G₁ : Finset J) (t_star : J)
    (b₀ b₁ : Fin 3 → K) (hli : LinearIndependent K ![b₀, b₁])
    (hdim0 : finrank K (Submodule.span K (Set.range (fun t : G₀ => W_J t.1))) ≤ 2)
    (hdim1 : finrank K (Submodule.span K (Set.range (fun t : G₁ => W_J t.1))) ≤ 3)
    (hR0 : fixedRowSpaceW64 b₀ ≤ Submodule.span K (Set.range (fun t : G₀ => W_J t.1)) ⊔ Submodule.span K {W_J t_star})
    (hR1 : fixedRowSpaceW64 b₁ ≤ Submodule.span K (Set.range (fun t : G₁ => W_J t.1)) ⊔ Submodule.span K {W_J t_star}) :
    ∃ w : Fin 3 → K, w ≠ 0 ∧ ∀ M ∈ Submodule.span K (Set.range (fun t : G₁ => W_J t.1)), M *ᵥ w = 0 := by
  let S₀ := Submodule.span K (Set.range (fun t : G₀ => W_J t.1))
  let S₁ := Submodule.span K (Set.range (fun t : G₁ => W_J t.1))
  let L := Submodule.span K {W_J t_star}
  have hb0_ne : b₀ ≠ 0 := fun h => Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [Fin.sum_univ_two, h]) 0 |> one_ne_zero
  have hb1_ne : b₁ ≠ 0 := fun h => Fintype.linearIndependent_iff.mp hli ![0, 1] (by simp [Fin.sum_univ_two, h]) 1 |> one_ne_zero
  have hfinR0 : finrank K (fixedRowSpaceW64 b₀) = 3 := finrank_fixedRowSpace_w64 hb0_ne
  have hfinR1 : finrank K (fixedRowSpaceW64 b₁) = 3 := finrank_fixedRowSpace_w64 hb1_ne
  have hL_le1 : finrank K L ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
  change finrank K S₀ ≤ 2 at hdim0; change finrank K S₁ ≤ 3 at hdim1
  have hS0L : finrank K ↥(S₀ ⊔ L) ≤ 3 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq S₀ L; omega
  have hR0_eq : fixedRowSpaceW64 b₀ = S₀ ⊔ L := Submodule.eq_of_le_of_finrank_eq hR0 (by
    have hle : finrank K (fixedRowSpaceW64 b₀) ≤ finrank K ↥(S₀ ⊔ L) := Submodule.finrank_mono hR0; omega)
  have hW_in_R0 : W_J t_star ∈ fixedRowSpaceW64 b₀ := hR0_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hW_ne : W_J t_star ≠ 0 := fun h0 => by
    have : L = ⊥ := by simp [L, h0]
    rw [this, sup_bot_eq] at hR0_eq
    have : finrank K (fixedRowSpaceW64 b₀) ≤ 2 := hR0_eq ▸ hdim0
    omega
  have hW_not_R1 : W_J t_star ∉ fixedRowSpaceW64 b₁ := fun hm => hW_ne (by
    have hm' : W_J t_star ∈ fixedRowSpaceW64 b₀ ⊓ fixedRowSpaceW64 b₁ := ⟨hW_in_R0, hm⟩
    rwa [fixedRowSpace_inf_eq_bot_w64 hli, Submodule.mem_bot] at hm')
  have hR1L_dim : finrank K ↥(fixedRowSpaceW64 b₁ ⊔ L) = 4 := by
    have hinf : fixedRowSpaceW64 b₁ ⊓ L = ⊥ := by
      rw [eq_bot_iff]; rintro M ⟨hmR, hmL⟩; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmL
      by_cases hc0 : c = 0
      · subst hc0; simp [← hc]
      · exact False.elim (hW_not_R1 (by rw [← hc] at hmR; exact (Submodule.smul_mem_iff _ hc0).mp hmR))
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (fixedRowSpaceW64 b₁) L
    have hL1 : finrank K L = 1 := finrank_span_singleton hW_ne
    rw [hinf, finrank_bot, add_zero, hfinR1, hL1] at hs; exact hs
  have hS1L_dim : finrank K ↥(S₁ ⊔ L) ≤ 4 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq S₁ L; omega
  have hR1L_le : fixedRowSpaceW64 b₁ ⊔ L ≤ S₁ ⊔ L := sup_le hR1 le_sup_right
  have hS1L_eq : fixedRowSpaceW64 b₁ ⊔ L = S₁ ⊔ L := Submodule.eq_of_le_of_finrank_eq hR1L_le (by
    have hle := Submodule.finrank_mono hR1L_le; omega)
  have hS1_sub : S₁ ≤ fixedRowSpaceW64 b₁ ⊔ fixedRowSpaceW64 b₀ := by
    intro M hM; have h1 : M ∈ fixedRowSpaceW64 b₁ ⊔ L := hS1L_eq ▸ Submodule.mem_sup_left hM
    exact (sup_le le_sup_left (le_sup_right.trans' (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hW_in_R0)))) h1
  let dotMap : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun w k => if k = 0 then b₀ ⬝ᵥ w else b₁ ⬝ᵥ w
      map_add' := fun w₁ w₂ => by ext k; fin_cases k <;> simp [dotProduct_add]
      map_smul' := fun r w => by ext k; fin_cases k <;> simp [dotProduct_smul] }
  have hker_pos : dotMap.ker ≠ ⊥ := fun hb => by
    have hd := dotMap.finrank_range_add_finrank_ker
    have hle := dotMap.range.finrank_le
    rw [hb, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_pos
  have hwb0 : b₀ ⬝ᵥ w = 0 := by simpa [dotMap] using congrFun (LinearMap.mem_ker.mp hw_mem) 0
  have hwb1 : b₁ ⬝ᵥ w = 0 := by simpa [dotMap] using congrFun (LinearMap.mem_ker.mp hw_mem) 1
  refine ⟨w, hw_ne, fun M hM => ?_⟩
  obtain ⟨M₁, ⟨u₁, rfl⟩, M₀, ⟨u₀, rfl⟩, hsum⟩ := Submodule.mem_sup.mp (hS1_sub hM)
  rw [← hsum, Matrix.add_mulVec]
  have hkill : ∀ u b : Fin 3 → K, b ⬝ᵥ w = 0 → vecMulVec u b *ᵥ w = 0 := fun u b hb => by
    ext r; simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc]; rw [← Finset.mul_sum]
    change u r * (b ⬝ᵥ w) = 0; rw [hb, mul_zero]
  rw [hkill u₁ b₁ hwb1, hkill u₀ b₀ hwb0, add_zero]

lemma rref_v_trichotomy_w64 {J : Type*} [Fintype J] (hJ12 : Fintype.card J = 12)
    (A_c : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hAc3 : finrank K A_c = 3)
    (U_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K) (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (v_J : J → Fin 3 → K) (hv_nz : ∀ t, v_J t ≠ 0)
    (hker3 : finrank K (Fintype.linearCombination K W_J).ker = 3)
    (hU_inj : Function.Injective (fun (A : A_c) (t : J) => U_J t A.1))
    (hrel_Ac : ∀ A ∈ A_c, ∀ b : Fin 3 → K, (∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t) = 0) :
    ∃ (piv : Fin 3 → J) (A_b : Fin 3 → A_c) (G_p : Fin 3 → Finset J) (J_zero : Finset J),
      Function.Injective piv ∧ LinearIndependent K A_b ∧
      (∀ p q : Fin 3, piv q ∈ G_p p ↔ q = p) ∧
      (∀ p t, t ∈ G_p p ↔ U_J t (A_b p).1 ≠ 0) ∧
      (∀ t, t ∈ J_zero ↔ ∀ p : Fin 3, t ∉ G_p p) ∧
      (∀ p, ∃ w : J → K, (∑ t : J, w t • W_J t) = 0 ∧
        (∀ q, w (piv q) = if q = p then 1 else 0) ∧ (∀ t, w t ≠ 0 → t ∈ G_p p)) ∧
      (∀ p : Fin 3, ∀ t ∈ G_p p, ∃ lam : K, lam ≠ 0 ∧ v_J t = lam • v_J (piv p)) ∧
      ((∃ b₀ b₁ : Fin 3 → K, LinearIndependent K ![b₀, b₁] ∧ ∀ p, v_J (piv p) ⬝ᵥ b₀ = 0 ∧ v_J (piv p) ⬝ᵥ b₁ = 0) ∨
       (∃ b₂ : Fin 3 → K, b₂ ≠ 0 ∧ (∀ p, v_J (piv p) ⬝ᵥ b₂ = 0) ∧
         (Pairwise (fun p q => Disjoint (G_p p) (G_p q)) ∨
          ∃ p₁ p₂ p₃ : Fin 3, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ (∀ p : Fin 3, p = p₁ ∨ p = p₂ ∨ p = p₃) ∧
            Disjoint (G_p p₁ ∪ G_p p₂) (G_p p₃) ∧
            ∃ b₃ : Fin 3 → K, v_J (piv p₁) ⬝ᵥ b₃ = 0 ∧ v_J (piv p₂) ⬝ᵥ b₃ = 0 ∧ v_J (piv p₃) ⬝ᵥ b₃ = 1)) ∨
       (Pairwise (fun p q => Disjoint (G_p p) (G_p q)) ∧
         ∃ b : Fin 3 → Fin 3 → K, LinearIndependent K b ∧ ∀ q p : Fin 3, v_J (piv q) ⬝ᵥ b p = if q = p then 1 else 0)) := by
  obtain ⟨piv, A_b, G_p, J_zero, hpiv_inj, hAb_li, hqp, hGp, _, hJz, hw, hlock⟩ :=
    lemma59_5a_rref_fiber_lock_w64 A_c hAc3 U_J W_J v_J hv_nz hker3 hU_inj hrel_Ac
  refine ⟨piv, A_b, G_p, J_zero, hpiv_inj, hAb_li, hqp, hGp, hJz, hw, hlock, ?_⟩
  let V_sp := Submodule.span K (Set.range (fun p : Fin 3 => v_J (piv p)))
  have hV_le : finrank K V_sp ≤ 3 := Submodule.finrank_le _ |>.trans (by simp)
  have hdisj_of : ∀ p q : Fin 3, (∀ c : K, v_J (piv q) ≠ c • v_J (piv p)) → Disjoint (G_p p) (G_p q) := fun p q hnc => by
    rw [Finset.disjoint_left]; intro t htp htq
    obtain ⟨l₁, hl1, hv1⟩ := hlock p t htp; obtain ⟨l₂, hl2, hv2⟩ := hlock q t htq
    exact hnc (l₂⁻¹ * l₁) (by rw [mul_smul, ← hv1, hv2, smul_smul, inv_mul_cancel₀ hl2, one_smul])
  by_cases hV1 : finrank K V_sp ≤ 1
  · left
    have hO_ge2 : 2 ≤ finrank K (coordinateOrthogonal V_sp) := by rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
    obtain ⟨b₀, hb₀, hb₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show coordinateOrthogonal V_sp ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hO_ge2; omega)
    obtain ⟨b₁, hb₁, hb₁_n⟩ : ∃ b₁ ∈ coordinateOrthogonal V_sp, b₁ ∉ Submodule.span K {b₀} := by
      by_contra! hle; have h1 := Submodule.finrank_mono hle; rw [finrank_span_singleton hb₀_ne] at h1; omega
    have hli : LinearIndependent K ![b₀, b₁] := by
      rw [Fintype.linearIndependent_iff]; intro f hf
      by_cases hf1 : f 1 = 0
      · have hf0 : f 0 = 0 := by
          have : f 0 • b₀ = 0 := by simpa [Fin.sum_univ_two, hf1] using hf
          exact (smul_eq_zero.mp this).resolve_right hb₀_ne
        intro k; fin_cases k <;> assumption
      · exfalso; apply hb₁_n; rw [Submodule.mem_span_singleton]
        refine ⟨-(f 1)⁻¹ * f 0, ?_⟩
        have h1 : f 1 • b₁ = -(f 0 • b₀) := eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using hf)
        calc (-(f 1)⁻¹ * f 0) • b₀ = (f 1)⁻¹ • (-(f 0 • b₀)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
          _ = (f 1)⁻¹ • (f 1 • b₁) := by rw [← h1]
          _ = b₁ := by rw [smul_smul, inv_mul_cancel₀ hf1, one_smul]
    refine ⟨b₀, b₁, hli, fun p => ⟨?_, ?_⟩⟩
    · exact hb₀ _ (Submodule.subset_span ⟨p, rfl⟩)
    · exact hb₁ _ (Submodule.subset_span ⟨p, rfl⟩)
  · by_cases hV2 : finrank K V_sp = 2
    · right; left
      have hO1 : finrank K (coordinateOrthogonal V_sp) = 1 := by
        rw [finrank_coordinateOrthogonal, Fintype.card_fin, hV2]
      obtain ⟨b₂, hb₂, hb₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show coordinateOrthogonal V_sp ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hO1; omega)
      refine ⟨b₂, hb₂_ne, fun p => hb₂ _ (Submodule.subset_span ⟨p, rfl⟩), ?_⟩
      by_cases hpw : Pairwise (fun p q => ∀ c : K, v_J (piv q) ≠ c • v_J (piv p))
      · left; exact fun p q hpq => hdisj_of p q (hpw hpq)
      · right; simp only [Pairwise, not_forall, not_not] at hpw
        obtain ⟨p₁, p₂, hp12, c, hcol⟩ := hpw
        obtain ⟨p₃, hp13, hp23⟩ : ∃ p₃ : Fin 3, p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
          fin_cases p₁ <;> fin_cases p₂ <;> first | contradiction | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
        have hc3 : ∀ p : Fin 3, p = p₁ ∨ p = p₂ ∨ p = p₃ := by
          have hfin3 : ∀ a₁ a₂ a₃ p : Fin 3, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → p = a₁ ∨ p = a₂ ∨ p = a₃ := by decide
          exact fun p => hfin3 p₁ p₂ p₃ p hp12 hp13 hp23
        have hnc : ∀ k : K, v_J (piv p₃) ≠ k • v_J (piv p₁) := fun k hk => by
          have hsub : V_sp ≤ Submodule.span K {v_J (piv p₁)} := by
            rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; change v_J (piv p) ∈ Submodule.span K {v_J (piv p₁)}
            rw [Submodule.mem_span_singleton]
            rcases hc3 p with rfl | rfl | rfl
            · exact ⟨1, one_smul _ _⟩
            · exact ⟨c, hcol.symm⟩
            · exact ⟨k, hk.symm⟩
          have := (Submodule.finrank_mono hsub).trans (finrank_span_singleton (hv_nz (piv p₁))).le; omega
        have hnc2 : ∀ k : K, v_J (piv p₃) ≠ k • v_J (piv p₂) := fun k hk =>
          hnc (k * c) (by rw [hk, hcol, smul_smul])
        have hdisj : Disjoint (G_p p₁ ∪ G_p p₂) (G_p p₃) :=
          Finset.disjoint_union_left.mpr ⟨hdisj_of p₁ p₃ hnc, hdisj_of p₂ p₃ hnc2⟩
        have hnot_ort : ¬ (coordinateOrthogonal (Submodule.span K {v_J (piv p₁)}) ≤ coordinateOrthogonal (Submodule.span K {v_J (piv p₃)})) := fun hle => by
          have ho1 : finrank K (coordinateOrthogonal (Submodule.span K {v_J (piv p₁)})) = 2 := by
            rw [finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton (hv_nz (piv p₁))]
          have hsp_eq : coordinateOrthogonal (Submodule.span K {v_J (piv p₁)}) = coordinateOrthogonal (Submodule.span K {v_J (piv p₃)}) :=
            Submodule.eq_of_le_of_finrank_eq hle (by rw [ho1, finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton (hv_nz (piv p₃))])
          have hv3_in : v_J (piv p₃) ∈ coordinateOrthogonal (coordinateOrthogonal (Submodule.span K {v_J (piv p₁)})) := by
            intro x hx; rw [hsp_eq] at hx
            change x ⬝ᵥ v_J (piv p₃) = 0; rw [dotProduct_comm]; exact hx _ (Submodule.subset_span (Set.mem_singleton _))
          have hdbl : Submodule.span K {v_J (piv p₁)} = coordinateOrthogonal (coordinateOrthogonal (Submodule.span K {v_J (piv p₁)})) :=
            Submodule.eq_of_le_of_finrank_eq (fun v hv w hw => by change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv)
              (by rw [finrank_coordinateOrthogonal, finrank_coordinateOrthogonal, Fintype.card_fin, finrank_span_singleton (hv_nz (piv p₁))])
          rw [← hdbl, Submodule.mem_span_singleton] at hv3_in; obtain ⟨k, hk⟩ := hv3_in; exact hnc k hk.symm
        obtain ⟨b₃', hb₃'1, hb₃'n⟩ := SetLike.not_le_iff_exists.mp hnot_ort
        have hdot0 : v_J (piv p₁) ⬝ᵥ b₃' = 0 := hb₃'1 _ (Submodule.subset_span (Set.mem_singleton _))
        have hdot_nz : v_J (piv p₃) ⬝ᵥ b₃' ≠ 0 := fun h0 => hb₃'n fun x hx => by
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx; rw [← hr, map_smul]
          exact congrArg (r • ·) h0 |>.trans (smul_zero r)
        let b₃ := (v_J (piv p₃) ⬝ᵥ b₃')⁻¹ • b₃'
        refine ⟨p₁, p₂, p₃, hp12, hp13, hp23, hc3, hdisj, b₃, ?_, ?_, ?_⟩
        · simp [b₃, dotProduct_smul, hdot0]
        · have hb3_p1 : v_J (piv p₁) ⬝ᵥ b₃ = 0 := by simp [b₃, dotProduct_smul, hdot0]
          rw [hcol, smul_dotProduct, hb3_p1, smul_zero]
        · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdot_nz]
    · right; right
      have hV3 : finrank K V_sp = 3 := by omega
      have hv_li : LinearIndependent K (fun p : Fin 3 => v_J (piv p)) :=
        linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact hV3.symm)
      have hdisj : Pairwise (fun p q => Disjoint (G_p p) (G_p q)) := fun p q hpq =>
        hdisj_of p q fun c hc => hpq (Fintype.linearIndependent_iff.mp hv_li
          (fun x : Fin 3 => (if x = q then (1 : K) else 0) - (if x = p then c else 0)) (by
          have hs : (∑ x : Fin 3, ((if x = q then (1 : K) else 0) - (if x = p then c else 0)) • v_J (piv x)) =
              v_J (piv q) - c • v_J (piv p) := by
            simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          change (∑ x : Fin 3, ((if x = q then (1 : K) else 0) - (if x = p then c else 0)) • v_J (piv x)) = 0
          rw [hs, sub_eq_zero]; exact hc) q |> fun hq => by simp [hpq.symm] at hq)
      have hV_top : V_sp = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hV3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
      let bV : Basis (Fin 3) K (Fin 3 → K) := Basis.mk hv_li (le_of_eq hV_top.symm)
      let b : Fin 3 → Fin 3 → K := fun p j => bV.coord p (Pi.single j 1)
      have hb_dot : ∀ q p : Fin 3, v_J (piv q) ⬝ᵥ b p = if q = p then 1 else 0 := fun q p => by
        have hv_sum : v_J (piv q) = ∑ j : Fin 3, v_J (piv q) j • Pi.single j (1 : K) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : v_J (piv q) ⬝ᵥ b p = bV.coord p (v_J (piv q)) := by
          conv_rhs => rw [hv_sum, map_sum]
          rw [dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
        rw [h1, ← Basis.mk_apply hv_li (le_of_eq hV_top.symm) q, bV.coord_apply, bV.repr_self, Finsupp.single_apply] <;> simp [eq_comm]
      have hb_li : LinearIndependent K b := by
        rw [Fintype.linearIndependent_iff]; intro f hf p
        have h0 := congrArg (fun v => v_J (piv p) ⬝ᵥ v) hf
        rw [dotProduct_zero] at h0
        have hs : v_J (piv p) ⬝ᵥ (∑ q : Fin 3, f q • b q) = f p := by
          rw [dotProduct_sum]; simp_rw [dotProduct_smul, hb_dot]; simp [Finset.sum_ite_eq']
        exact hs.symm.trans h0
      exact ⟨hdisj, b, hb_li, hb_dot⟩

/-- Shared RREF trichotomy closure for `Thm 59.5` over arbitrary `[Field K]`. -/
lemma rref_trichotomy_close_w64 {J : Type*} [Fintype J] (hJ12 : Fintype.card J = 12)
    (A_c : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hAc3 : finrank K A_c = 3)
    (U_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K)
    (b_J : J → Matrix (Fin 3) (Fin 3) K →ₗ[K] K)
    (W_J : J → Matrix (Fin 3) (Fin 3) K)
    (v_J : J → Fin 3 → K) (hv_nz : ∀ t, v_J t ≠ 0)
    (hker3 : finrank K (Fintype.linearCombination K W_J).ker = 3)
    (hU_inj : Function.Injective (fun (A : A_c) (t : J) => U_J t A.1))
    (hrel_Ac : ∀ A ∈ A_c, ∀ b : Fin 3 → K, (∑ t : J, (U_J t A * (v_J t ⬝ᵥ b)) • W_J t) = 0)
    (hBe2 : ∀ b u : Fin 3 → K, ∃ x : J → K, (∀ t, v_J t ⬝ᵥ b = 0 → x t = 0) ∧ (∑ t, x t • W_J t) = vecMulVec u b)
    (T_rem : Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K →ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (h_Trem_eq : ∀ A ∈ A_c, ∀ B, T_rem A B = ∑ t : J, (U_J t A * b_J t B) • W_J t)
    (h_P1 : ∀ A ∈ A_c, A ≠ 0 → ∀ w ≠ 0, ∃ b₀ b₁ : Fin 3 → K, T_rem A (rowsB3W64 b₀ b₁) *ᵥ w ≠ 0)
    (h_P2_all2 : ∀ A ∈ A_c, A ≠ 0 →
      2 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem A (rowsB3W64 b.1 b.2)))))
    (h_P2_two3 : ∀ A_b : Fin 3 → A_c, LinearIndependent K A_b →
      ∃ p₁ p₂ : Fin 3, p₁ ≠ p₂ ∧
        3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p₁).1 (rowsB3W64 b.1 b.2)))) ∧
        3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p₂).1 (rowsB3W64 b.1 b.2)))))
    (h_P3 : 4 ≤ finrank K (Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) => T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2)))))
    (h_P4 : ∀ A₁ A₂ : A_c, LinearIndependent K ![A₁, A₂] →
      (∃ b₀ b₁ : Fin 3 → K, (b₀ ≠ 0 ∨ b₁ ≠ 0) ∧
        T_rem A₁.1 (rowsB3W64 b₀ b₁) = 0 ∧ T_rem A₂.1 (rowsB3W64 b₀ b₁) = 0) →
      4 ≤ finrank K (Submodule.span K (Set.range (fun p : ((K × K) × (Fin 3 → K) × (Fin 3 → K)) =>
        T_rem (p.1.1 • A₁.1 + p.1.2 • A₂.1) (rowsB3W64 p.2.1 p.2.2))))) :
    False := by
  obtain ⟨piv, A_b, G_p, J_zero, hpiv_inj, hAb_li, hqp, hGp, hJz, hw, hlock, htri⟩ :=
    rref_v_trichotomy_w64 hJ12 A_c hAc3 U_J W_J v_J hv_nz hker3 hU_inj hrel_Ac
  have hAb_ne : ∀ p : Fin 3, (A_b p).1 ≠ 0 := fun p h0 =>
    have hAp0 : A_b p = 0 := Subtype.ext h0
    have hsum0 : (∑ x : Fin 3, (if x = p then (1 : K) else 0) • A_b x) = 0 := by
      rw [Finset.sum_eq_single p]
      · simp [hAp0]
      · intro q _ hqp; simp [hqp]
      · intro hm; exact False.elim (hm (Finset.mem_univ p))
    (one_ne_zero : (1 : K) ≠ 0) (by
      have := Fintype.linearIndependent_iff.mp hAb_li (fun x => if x = p then (1 : K) else 0) hsum0 p
      simpa using this.symm)
  have hGp_dim1 : ∀ p : Fin 3, finrank K (Submodule.span K (Set.range (fun t : G_p p => W_J t.1))) ≤ (G_p p).card - 1 := fun p => by
    obtain ⟨w, hws, hwp, hwsupp⟩ := hw p
    exact span_W_dim_le_sub_rels_w64 W_J (G_p p) (k := 1) (fun _ => piv p) (fun _ => (hqp p p).mpr rfl) (fun _ => w)
      (fun _ => hws) (fun _ t ht => hwsupp t ht) (fun r s => by fin_cases r; fin_cases s; simp [hwp p])
  have h_Trem_Gp : ∀ p : Fin 3, ∀ B, T_rem (A_b p).1 B ∈ Submodule.span K (Set.range (fun t : G_p p => W_J t.1)) := fun p B => by
    rw [h_Trem_eq (A_b p).1 (A_b p).2 B]
    have h0_not : (∑ t ∈ Finset.univ.filter (fun t : J => t ∉ G_p p), (U_J t (A_b p).1 * b_J t B) • W_J t) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have h0 : U_J t (A_b p).1 = 0 := by by_contra hnz; exact (Finset.mem_filter.mp ht).2 ((hGp p t).mpr hnz)
        rw [h0, zero_mul, zero_smul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : J => t ∈ G_p p), h0_not, add_zero]
    exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, rfl⟩)
  have h_Gp3 : ∀ p : Fin 3, 3 ≤ (G_p p).card := fun p => by
    have h2 := h_P2_all2 (A_b p).1 (A_b p).2 (hAb_ne p)
    have hsub : Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p).1 (rowsB3W64 b.1 b.2))) ≤
        Submodule.span K (Set.range (fun t : G_p p => W_J t.1)) := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact h_Trem_Gp p (rowsB3W64 b.1 b.2)
    have hle := (Submodule.finrank_mono hsub).trans (hGp_dim1 p)
    have hne0 : 1 ≤ (G_p p).card := Finset.card_pos.mpr ⟨piv p, (hqp p p).mpr rfl⟩
    omega
  obtain ⟨q₁, q₂, hq12, hq1_3, hq2_3⟩ := h_P2_two3 A_b hAb_li
  have h_Gp_ge4 : ∀ p : Fin 3,
      3 ≤ finrank K (Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p).1 (rowsB3W64 b.1 b.2)))) →
      4 ≤ (G_p p).card := fun p h3 => by
    have hsub : Submodule.span K (Set.range (fun b : (Fin 3 → K) × (Fin 3 → K) => T_rem (A_b p).1 (rowsB3W64 b.1 b.2))) ≤
        Submodule.span K (Set.range (fun t : G_p p => W_J t.1)) := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact h_Trem_Gp p (rowsB3W64 b.1 b.2)
    have hle := (Submodule.finrank_mono hsub).trans (hGp_dim1 p)
    have := h_Gp3 p; omega
  have h_pair_contr : ∀ p₁ p₂ : Fin 3, p₁ ≠ p₂ → (G_p p₁ ∪ G_p p₂).card ≤ 5 → False := fun p₁ p₂ hp12 hcard5 => by
    let U12 := G_p p₁ ∪ G_p p₂
    obtain ⟨w₁, hw1s, hw1p, hw1supp⟩ := hw p₁
    obtain ⟨w₂, hw2s, hw2p, hw2supp⟩ := hw p₂
    have hdim3 : finrank K (Submodule.span K (Set.range (fun t : U12 => W_J t.1))) ≤ 3 := by
      have hsub := span_W_dim_le_sub_rels_w64 W_J U12 (k := 2) ![piv p₁, piv p₂]
        (fun r => by fin_cases r <;> [exact Finset.mem_union_left _ ((hqp p₁ p₁).mpr rfl); exact Finset.mem_union_right _ ((hqp p₂ p₂).mpr rfl)])
        ![w₁, w₂] (fun r => by fin_cases r <;> [exact hw1s; exact hw2s])
        (fun r t ht => by fin_cases r <;> [exact Finset.mem_union_left _ (hw1supp t ht); exact Finset.mem_union_right _ (hw2supp t ht)])
        (fun r s => by fin_cases r <;> fin_cases s <;> simp [hw1p, hw2p, hp12, hp12.symm])
      change _ ≤ (G_p p₁ ∪ G_p p₂).card - 2 at hsub; omega
    have hAb_pair : LinearIndependent K ![A_b p₁, A_b p₂] := by
      rw [Fintype.linearIndependent_iff]; intro f hf
      have hsum : (∑ p : Fin 3, (if p = p₁ then f 0 else if p = p₂ then f 1 else 0) • A_b p) =
          ∑ i : Fin 2, f i • ![A_b p₁, A_b p₂] i := by
        have hp1_v : p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2 := by fin_cases p₁ <;> simp
        have hp2_v : p₂ = 0 ∨ p₂ = 1 ∨ p₂ = 2 := by fin_cases p₂ <;> simp
        rw [Fin.sum_univ_two, Fin.sum_univ_three]
        rcases hp1_v with rfl | rfl | rfl <;> rcases hp2_v with rfl | rfl | rfl <;>
          first | exact absurd rfl hp12 | (simp; try exact add_comm _ _)
      have h0 := Fintype.linearIndependent_iff.mp hAb_li (fun p => if p = p₁ then f 0 else if p = p₂ then f 1 else 0) (hsum.trans hf)
      intro i; fin_cases i
      · simpa [hp12] using h0 p₁
      · simpa [hp12.symm] using h0 p₂
    let ev : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] (U12 → K) :=
      { toFun := fun b t => b_J t.1 (rowsB3W64 b.1 b.2)
        map_add' := fun b b' => funext fun t => by simp [rowsB3_add_w64, map_add]
        map_smul' := fun r b => funext fun t => by simp [rowsB3_smul_w64, map_smul] }
    have hker_ne : ev.ker ≠ ⊥ := fun hb => by
      have hd := ev.finrank_range_add_finrank_ker
      have hle := ev.range.finrank_le
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
      rw [hb, finrank_bot, add_zero, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
      change _ ≤ (G_p p₁ ∪ G_p p₂).card at hle; omega
    obtain ⟨⟨b₀, b₁⟩, hker_mem, hb_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hb_disj : b₀ ≠ 0 ∨ b₁ ≠ 0 := by by_contra! h0; exact hb_ne (Prod.ext h0.1 h0.2)
    have hkill : ∀ p ∈ ({p₁, p₂} : Finset (Fin 3)), T_rem (A_b p).1 (rowsB3W64 b₀ b₁) = 0 := fun p hp => by
      rw [h_Trem_eq (A_b p).1 (A_b p).2]; apply Finset.sum_eq_zero; intro t _
      by_cases ht : t ∈ U12
      · have hbt0 := congrFun (LinearMap.mem_ker.mp hker_mem) ⟨t, ht⟩
        change b_J t (rowsB3W64 b₀ b₁) = 0 at hbt0; rw [hbt0, mul_zero, zero_smul]
      · have hU0 : U_J t (A_b p).1 = 0 := by
          by_contra hnz; apply ht
          rcases Finset.mem_insert.mp hp with rfl | h2
          · exact Finset.mem_union_left _ ((hGp p t).mpr hnz)
          · rw [Finset.mem_singleton.mp h2] at hnz; exact Finset.mem_union_right _ ((hGp p₂ t).mpr hnz)
        rw [hU0, zero_mul, zero_smul]
    have h4 := h_P4 (A_b p₁) (A_b p₂) hAb_pair ⟨b₀, b₁, hb_disj, hkill p₁ (Finset.mem_insert_self _ _), hkill p₂ (by simp)⟩
    have hsub : Submodule.span K (Set.range (fun p : ((K × K) × (Fin 3 → K) × (Fin 3 → K)) =>
        T_rem (p.1.1 • (A_b p₁).1 + p.1.2 • (A_b p₂).1) (rowsB3W64 p.2.1 p.2.2))) ≤
        Submodule.span K (Set.range (fun t : U12 => W_J t.1)) := by
      rw [Submodule.span_le]; rintro _ ⟨⟨⟨c₁, c₂⟩, ⟨x₀, x₁⟩⟩, rfl⟩
      dsimp only
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨⟨t.1, Finset.mem_union_left _ t.2⟩, rfl⟩) (h_Trem_Gp p₁ _)))
        (Submodule.smul_mem _ _ (Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨⟨t.1, Finset.mem_union_right _ t.2⟩, rfl⟩) (h_Trem_Gp p₂ _)))
    have := (Submodule.finrank_mono hsub).trans hdim3; omega
  rcases htri with ⟨b₀, b₁, hli01, hkill0⟩ | ⟨b₂, hb2_ne, hkill2, h2⟩ | ⟨hdisj, b, hb_li, hb_dot⟩
  · have hkill_all : ∀ p : Fin 3, ∀ t ∈ G_p p, v_J t ⬝ᵥ b₀ = 0 ∧ v_J t ⬝ᵥ b₁ = 0 := fun p t ht => by
      obtain ⟨lam, _, hv⟩ := hlock p t ht
      exact ⟨by simp [hv, smul_dotProduct, (hkill0 p).1], by simp [hv, smul_dotProduct, (hkill0 p).2]⟩
    have hsub0 : fixedRowSpaceW64 b₀ ≤ Submodule.span K (Set.range (fun t : J_zero => W_J t.1)) :=
      span_from_Be2_le_w64 W_J v_J hBe2 J_zero b₀ fun t ht => by
        have hnot : ∃ p, t ∈ G_p p := by by_contra! hn; exact ht ((hJz t).mpr hn)
        obtain ⟨p, hp⟩ := hnot; exact (hkill_all p t hp).1
    have hsub1 : fixedRowSpaceW64 b₁ ≤ Submodule.span K (Set.range (fun t : J_zero => W_J t.1)) :=
      span_from_Be2_le_w64 W_J v_J hBe2 J_zero b₁ fun t ht => by
        have hnot : ∃ p, t ∈ G_p p := by by_contra! hn; exact ht ((hJz t).mpr hn)
        obtain ⟨p, hp⟩ := hnot; exact (hkill_all p t hp).2
    have hb0_ne : b₀ ≠ 0 := fun h => Fintype.linearIndependent_iff.mp hli01 ![1, 0] (by simp [Fin.sum_univ_two, h]) 0 |> one_ne_zero
    have hb1_ne : b₁ ≠ 0 := fun h => Fintype.linearIndependent_iff.mp hli01 ![0, 1] (by simp [Fin.sum_univ_two, h]) 1 |> one_ne_zero
    have hsup6 : finrank K ↥(fixedRowSpaceW64 b₀ ⊔ fixedRowSpaceW64 b₁) = 6 := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (fixedRowSpaceW64 b₀) (fixedRowSpaceW64 b₁)
      rw [fixedRowSpace_inf_eq_bot_w64 hli01, finrank_bot, add_zero, finrank_fixedRowSpace_w64 hb0_ne, finrank_fixedRowSpace_w64 hb1_ne] at hs
      exact hs
    have hJz6 : 6 ≤ J_zero.card := by
      have h1 := (Submodule.finrank_mono (sup_le hsub0 hsub1)).trans (finrank_range_le_card (fun t : J_zero => W_J t.1))
      rw [hsup6, Fintype.card_coe] at h1; exact h1
    let S_nz := Finset.univ.filter (fun t : J => t ∉ J_zero)
    have hSnz_card : S_nz.card ≤ 6 := by
      have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun t : J => t ∈ J_zero)
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, hJ12] at hc
      dsimp only [S_nz]; omega
    obtain ⟨w₀, hw0s, hw0p, hw0supp⟩ := hw 0
    obtain ⟨w₁, hw1s, hw1p, hw1supp⟩ := hw 1
    obtain ⟨w₂, hw2s, hw2p, hw2supp⟩ := hw 2
    have hdim_nz : finrank K (Submodule.span K (Set.range (fun t : S_nz => W_J t.1))) ≤ 3 := by
      have hs := span_W_dim_le_sub_rels_w64 W_J S_nz piv
        (fun p => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => ((hJz (piv p)).mp hm p) ((hqp p p).mpr rfl)⟩)
        ![w₀, w₁, w₂] (fun r => by fin_cases r <;> assumption)
        (fun r t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm =>
          (hJz t).mp hm r (by fin_cases r <;> [exact hw0supp t ht; exact hw1supp t ht; exact hw2supp t ht])⟩)
        (fun r s => by fin_cases r <;> fin_cases s <;> simp [hw0p, hw1p, hw2p])
      omega
    have hsub_all : Submodule.span K (Set.range (fun p : A_c × (Fin 3 → K) × (Fin 3 → K) => T_rem p.1.1 (rowsB3W64 p.2.1 p.2.2))) ≤
        Submodule.span K (Set.range (fun t : S_nz => W_J t.1)) := by
      have hAb_sp : Submodule.span K (Set.range A_b) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hAb_li, Fintype.card_fin, hAc3])
      let bAb : Basis (Fin 3) K A_c := Basis.mk hAb_li (le_of_eq hAb_sp.symm)
      rw [Submodule.span_le]; rintro _ ⟨⟨A, ⟨x₀, x₁⟩⟩, rfl⟩; dsimp only; rw [h_Trem_eq A.1 A.2]
      have h0_not : (∑ t ∈ Finset.univ.filter (fun t : J => ¬ t ∉ J_zero), (U_J t A.1 * b_J t (rowsB3W64 x₀ x₁)) • W_J t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have htJ : t ∈ J_zero := not_not.mp (Finset.mem_filter.mp ht).2
          have hU0 : U_J t A.1 = 0 := by
            have hA_eq : A.1 = ∑ p : Fin 3, bAb.repr A p • (A_b p).1 := by
              have h1 := congrArg Subtype.val (bAb.sum_repr A).symm
              change A.1 = (∑ p : Fin 3, bAb.repr A p • bAb p).1 at h1
              conv_lhs => rw [h1, Submodule.coe_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Submodule.coe_smul, Basis.mk_apply hAb_li (le_of_eq hAb_sp.symm)]
            rw [hA_eq, map_sum]
            exact Finset.sum_eq_zero fun p _ => by
              rw [map_smul, smul_eq_mul]; have h0 : U_J t (A_b p).1 = 0 := by
                by_contra hnz; exact (hJz t).mp htJ p ((hGp p t).mpr hnz)
              rw [h0, mul_zero]
          rw [hU0, zero_mul, zero_smul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : J => t ∉ J_zero), h0_not, add_zero]
      exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)
    have := (Submodule.finrank_mono hsub_all).trans hdim_nz; omega
  · have hsub2 : fixedRowSpaceW64 b₂ ≤ Submodule.span K (Set.range (fun t : J_zero => W_J t.1)) :=
      span_from_Be2_le_w64 W_J v_J hBe2 J_zero b₂ fun t ht => by
        have hnot : ∃ p, t ∈ G_p p := by by_contra! hn; exact ht ((hJz t).mpr hn)
        obtain ⟨p, hp⟩ := hnot; obtain ⟨lam, _, hv⟩ := hlock p t hp
        rw [hv, smul_dotProduct, hkill2 p, smul_zero]
    have hJz3 : 3 ≤ J_zero.card := by
      have h1 := (Submodule.finrank_mono hsub2).trans (finrank_range_le_card (fun t : J_zero => W_J t.1))
      rw [finrank_fixedRowSpace_w64 hb2_ne, Fintype.card_coe] at h1; exact h1
    rcases h2 with hpw | ⟨p₁, p₂, p₃, hp12, hp13, hp23, hc3, hdisj, b₃, hb3_1, hb3_2, hb3_3⟩
    · have hdisj_Jz : ∀ p : Fin 3, Disjoint (G_p p) J_zero := fun p => Finset.disjoint_left.mpr fun t htp htJ => (hJz t).mp htJ p htp
      have hU : (G_p 0 ∪ G_p 1 ∪ G_p 2 ∪ J_zero).card ≤ 12 := by
        rw [← hJ12]; exact Finset.card_le_univ _
      have hc1 := Finset.card_union_of_disjoint (hpw (by decide : (0 : Fin 3) ≠ 1))
      have hc2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpw (by decide : (0 : Fin 3) ≠ 2), hpw (by decide : (1 : Fin 3) ≠ 2)⟩)
      have hc3' := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_Jz 0, hdisj_Jz 1⟩, hdisj_Jz 2⟩)
      have h0 := h_Gp3 0; have h1 := h_Gp3 1; have h2 := h_Gp3 2
      have hq1 := h_Gp_ge4 q₁ hq1_3; have hq2 := h_Gp_ge4 q₂ hq2_3
      have hq1_v : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 := by fin_cases q₁ <;> simp
      have hq2_v : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 := by fin_cases q₂ <;> simp
      rcases hq1_v with rfl | rfl | rfl <;> rcases hq2_v with rfl | rfl | rfl <;> first | exact absurd rfl hq12 | omega
    · have hdisj_Jz : Disjoint ((G_p p₁ ∪ G_p p₂) ∪ G_p p₃) J_zero := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun t h1 hJ => (hJz t).mp hJ p₁ h1,
          Finset.disjoint_left.mpr fun t h2 hJ => (hJz t).mp hJ p₂ h2⟩,
         Finset.disjoint_left.mpr fun t h3 hJ => (hJz t).mp hJ p₃ h3⟩
      have hU : ((G_p p₁ ∪ G_p p₂) ∪ G_p p₃ ∪ J_zero).card ≤ 12 := by
        rw [← hJ12]; exact Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj_Jz, Finset.card_union_of_disjoint hdisj] at hU
      by_cases hG3_4 : 4 ≤ (G_p p₃).card
      · exact h_pair_contr p₁ p₂ hp12 (by omega)
      · have hG3_3 : (G_p p₃).card = 3 := by have := h_Gp3 p₃; omega
        by_cases hG12_5 : (G_p p₁ ∪ G_p p₂).card ≤ 5
        · exact h_pair_contr p₁ p₂ hp12 hG12_5
        · have hJz_eq3 : J_zero.card = 3 := by omega
          have hsub_eq : fixedRowSpaceW64 b₂ = Submodule.span K (Set.range (fun t : J_zero => W_J t.1)) :=
            Submodule.eq_of_le_of_finrank_eq hsub2 (by
              have hle := Submodule.finrank_mono hsub2
              have hle' : finrank K (Submodule.span K (Set.range (fun t : J_zero => W_J t.1))) ≤ 3 :=
                (finrank_range_le_card (fun t : J_zero => W_J t.1)).trans (by rw [Fintype.card_coe, hJz_eq3])
              rw [finrank_fixedRowSpace_w64 hb2_ne] at hle ⊢; omega)
          have hsub3 : fixedRowSpaceW64 b₃ ≤ Submodule.span K (Set.range (fun t : ↥(G_p p₃ ∪ J_zero) => W_J t.1)) :=
            span_from_Be2_le_w64 W_J v_J hBe2 (G_p p₃ ∪ J_zero) b₃ fun t ht => by
              by_cases ht1 : t ∈ G_p p₁
              · obtain ⟨lam, _, hv⟩ := hlock p₁ t ht1; rw [hv, smul_dotProduct, hb3_1, smul_zero]
              · by_cases ht2 : t ∈ G_p p₂
                · obtain ⟨lam, _, hv⟩ := hlock p₂ t ht2; rw [hv, smul_dotProduct, hb3_2, smul_zero]
                · exfalso; apply ht
                  have : t ∈ J_zero := (hJz t).mpr fun p => by
                    rcases hc3 p with rfl | rfl | rfl
                    · exact ht1
                    · exact ht2
                    · exact fun h3 => ht (Finset.mem_union_left _ h3)
                  exact Finset.mem_union_right _ this
          have hli23 : LinearIndependent K ![b₂, b₃] := by
            rw [Fintype.linearIndependent_iff]; intro f hf
            have hd : v_J (piv p₃) ⬝ᵥ (f 0 • b₂ + f 1 • b₃) = 0 := by
              simpa [Fin.sum_univ_two] using congrArg (fun v => v_J (piv p₃) ⬝ᵥ v) hf
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hkill2 p₃, hb3_3, smul_eq_mul, smul_eq_mul,
              mul_zero, zero_add, mul_one] at hd
            have hf0 : f 0 = 0 := by
              have h0 : f 0 • b₂ = 0 := by simpa [Fin.sum_univ_two, hd] using hf
              exact (smul_eq_zero.mp h0).resolve_right hb2_ne
            intro i; fin_cases i <;> assumption
          let dotMap : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
            { toFun := fun w k => if k = 0 then b₂ ⬝ᵥ w else b₃ ⬝ᵥ w
              map_add' := fun w₁ w₂ => by ext k; fin_cases k <;> simp [dotProduct_add]
              map_smul' := fun r w => by ext k; fin_cases k <;> simp [dotProduct_smul] }
          have hdot_surj : Function.Surjective dotMap := by
            have hker_dim : finrank K dotMap.ker = 1 := by
              have hkd : dotMap.ker = coordinateOrthogonal (Submodule.span K {b₂, b₃}) := by
                ext w; constructor
                · intro hw v hv
                  rcases Submodule.mem_span_insert.mp hv with ⟨c, v', hv', rfl⟩
                  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv'
                  change (c • b₂ + d • b₃) ⬝ᵥ w = 0
                  have h0 := congrFun (LinearMap.mem_ker.mp hw) 0; have h1 := congrFun (LinearMap.mem_ker.mp hw) 1
                  simp only [dotMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, one_ne_zero, Pi.zero_apply] at h0 h1
                  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, h0, h1, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
                · intro hw; rw [LinearMap.mem_ker]; ext k; fin_cases k
                  · change (if (0 : Fin 2) = 0 then b₂ ⬝ᵥ w else b₃ ⬝ᵥ w) = 0; rw [if_pos rfl]; exact hw b₂ (Submodule.subset_span (by simp))
                  · change (if (1 : Fin 2) = 0 then b₂ ⬝ᵥ w else b₃ ⬝ᵥ w) = 0; rw [if_neg (by decide)]; exact hw b₃ (Submodule.subset_span (by simp))
              rw [hkd, finrank_coordinateOrthogonal, Fintype.card_fin]
              have hsp2 : finrank K (Submodule.span K ({b₂, b₃} : Set (Fin 3 → K))) = 2 := by
                rw [show ({b₂, b₃} : Set (Fin 3 → K)) = Set.range ![b₂, b₃] from by ext x; simp [Fin.exists_fin_two, or_comm],
                  finrank_span_eq_card hli23, Fintype.card_fin]
              rw [hsp2]
            have hd := dotMap.finrank_range_add_finrank_ker
            rw [hker_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
            exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
              rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega))
          obtain ⟨w_p, hw_p⟩ := hdot_surj ![0, 1]
          have hwb2 : b₂ ⬝ᵥ w_p = 0 := by simpa [dotMap] using congrFun hw_p 0
          have hwb3 : b₃ ⬝ᵥ w_p = 1 := by simpa [dotMap] using congrFun hw_p 1
          let mulWp : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
            { toFun := fun M => M *ᵥ w_p, map_add' := fun _ _ => Matrix.add_mulVec _ _ _, map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
          have him_top : (Submodule.span K (Set.range (fun t : G_p p₃ => W_J t.1))).map mulWp = ⊤ := by
            rw [eq_top_iff]; intro u _
            have hm3 : vecMulVec u b₃ ∈ Submodule.span K (Set.range (fun t : G_p p₃ => W_J t.1)) ⊔ fixedRowSpaceW64 b₂ := by
              rw [hsub_eq, ← Submodule.span_union]
              have hu_eq : Set.range (fun t : G_p p₃ => W_J t.1) ∪ Set.range (fun t : J_zero => W_J t.1) =
                  Set.range (fun t : ↥(G_p p₃ ∪ J_zero) => W_J t.1) := by
                ext M; simp only [Set.mem_union, Set.mem_range]; constructor
                · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> [exact ⟨⟨t.1, Finset.mem_union_left _ t.2⟩, rfl⟩; exact ⟨⟨t.1, Finset.mem_union_right _ t.2⟩, rfl⟩]
                · rintro ⟨t, rfl⟩; rcases Finset.mem_union.mp t.2 with h1 | h2 <;> [exact Or.inl ⟨⟨t.1, h1⟩, rfl⟩; exact Or.inr ⟨⟨t.1, h2⟩, rfl⟩]
              rw [hu_eq]; exact hsub3 ⟨u, rfl⟩
            obtain ⟨M₃, hM3, M₂, ⟨u₂, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hm3
            refine ⟨M₃, hM3, ?_⟩; change M₃ *ᵥ w_p = u
            have hMw : (M₃ + vecMulVec u₂ b₂) *ᵥ w_p = M₃ *ᵥ w_p := by
              rw [Matrix.add_mulVec]; have : vecMulVec u₂ b₂ *ᵥ w_p = 0 := by
                ext r; simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc]; rw [← Finset.mul_sum]
                change u₂ r * (b₂ ⬝ᵥ w_p) = 0; rw [hwb2, mul_zero]
              rw [this, add_zero]
            rw [← hMw, hsum]; ext r; simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc]
            rw [← Finset.mul_sum]; change u r * (b₃ ⬝ᵥ w_p) = u r; rw [hwb3, mul_one]
          have hdim_le2 : finrank K ((Submodule.span K (Set.range (fun t : G_p p₃ => W_J t.1))).map mulWp) ≤ 2 :=
            (Submodule.finrank_map_le _ _).trans (by have := hGp_dim1 p₃; omega)
          rw [him_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_le2; omega
  · have h_all_eq : (G_p 0).card + (G_p 1).card + (G_p 2).card + J_zero.card = 12 := by
      have huni : G_p 0 ∪ G_p 1 ∪ G_p 2 ∪ J_zero = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases ht : t ∈ J_zero
        · right; exact ht
        · left; by_contra! h0
          exact ht ((hJz t).mpr fun p => by fin_cases p <;> [exact h0.1.1; exact h0.1.2; exact h0.2])
      have hdisj_Jz : Disjoint (G_p 0 ∪ G_p 1 ∪ G_p 2) J_zero := Finset.disjoint_left.mpr fun t ht htJ => by
        rcases Finset.mem_union.mp ht with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact (hJz t).mp htJ 0 h0
          · exact (hJz t).mp htJ 1 h1
        · exact (hJz t).mp htJ 2 h2
      have hc3 := Finset.card_union_of_disjoint hdisj_Jz
      have hc2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj (by decide : (0 : Fin 3) ≠ 2), hdisj (by decide : (1 : Fin 3) ≠ 2)⟩)
      have hc1 := Finset.card_union_of_disjoint (hdisj (by decide : (0 : Fin 3) ≠ 1)); rw [huni, Finset.card_univ, hJ12] at hc3; omega
    have h0 := h_Gp3 0; have h1 := h_Gp3 1; have h2 := h_Gp3 2; have hq1 := h_Gp_ge4 q₁ hq1_3; have hq2 := h_Gp_ge4 q₂ hq2_3
    have hJz_le1 : J_zero.card ≤ 1 := by
      have hq1_v : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 := by fin_cases q₁ <;> simp
      have hq2_v : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 := by fin_cases q₂ <;> simp
      rcases hq1_v with rfl | rfl | rfl <;> rcases hq2_v with rfl | rfl | rfl <;> first | exact absurd rfl hq12 | omega
    have hsub_Rb : ∀ p : Fin 3, fixedRowSpaceW64 (b p) ≤ Submodule.span K (Set.range (fun t : ↥(G_p p ∪ J_zero) => W_J t.1)) := fun p =>
      span_from_Be2_le_w64 W_J v_J hBe2 (G_p p ∪ J_zero) (b p) fun t ht => by
        by_cases htp : ∃ q : Fin 3, t ∈ G_p q
        · obtain ⟨q, hq⟩ := htp; have hqp_ne : q ≠ p := fun h => ht (Finset.mem_union_left _ (h ▸ hq))
          obtain ⟨lam, _, hv⟩ := hlock q t hq; rw [hv, smul_dotProduct, hb_dot q p, if_neg hqp_ne, smul_zero]
        · push Not at htp; exfalso; exact ht (Finset.mem_union_right _ ((hJz t).mpr htp))
    by_cases hJz0 : J_zero.card = 0
    · have hJz_empty : J_zero = ∅ := Finset.card_eq_zero.mp hJz0
      obtain ⟨p₀, hp₀_le⟩ : ∃ p₀ : Fin 3, (G_p p₀).card ≤ 4 := by by_contra! h5; have := h5 0; have := h5 1; have := h5 2; omega
      have hGp_eq_R : Submodule.span K (Set.range (fun t : G_p p₀ => W_J t.1)) = fixedRowSpaceW64 (b p₀) := by
        have hsub : fixedRowSpaceW64 (b p₀) ≤ Submodule.span K (Set.range (fun t : G_p p₀ => W_J t.1)) := by
          have := hsub_Rb p₀; rwa [hJz_empty, Finset.union_empty] at this
        have hbp_ne : b p₀ ≠ 0 := fun hz => by have := hb_dot p₀ p₀; simp [hz] at this
        have hle3 : finrank K (Submodule.span K (Set.range (fun t : G_p p₀ => W_J t.1))) ≤ 3 := (hGp_dim1 p₀).trans (by omega)
        exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_fixedRowSpace_w64 hbp_ne]; have := Submodule.finrank_mono hsub; rw [finrank_fixedRowSpace_w64 hbp_ne] at this; omega)).symm
      let dot1 : (Fin 3 → K) →ₗ[K] K := { toFun := fun w => b p₀ ⬝ᵥ w, map_add' := dotProduct_add _, map_smul' := fun r w => dotProduct_smul r _ w }
      have hker1 : dot1.ker ≠ ⊥ := fun hb => by
        have hd := dot1.finrank_range_add_finrank_ker
        have hle := dot1.range.finrank_le; rw [finrank_self] at hle
        rw [hb, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd; omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker1
      have hwb : b p₀ ⬝ᵥ w = 0 := LinearMap.mem_ker.mp hw_mem
      obtain ⟨b₀, b₁, hne0⟩ := h_P1 (A_b p₀).1 (A_b p₀).2 (hAb_ne p₀) w hw_ne
      apply hne0
      have hm : T_rem (A_b p₀).1 (rowsB3W64 b₀ b₁) ∈ fixedRowSpaceW64 (b p₀) := hGp_eq_R ▸ h_Trem_Gp p₀ _
      obtain ⟨u, hu⟩ := hm; rw [hu]
      ext r; simp only [Matrix.mulVec, vecMulVec, Matrix.of_apply, dotProduct, mul_assoc]; rw [← Finset.mul_sum]
      change u r * (b p₀ ⬝ᵥ w) = 0; rw [hwb, mul_zero]
    · have hJz1 : J_zero.card = 1 := by omega
      obtain ⟨t_star, ht_star⟩ := Finset.card_eq_one.mp hJz1
      obtain ⟨p₀, hp₀_3⟩ : ∃ p₀ : Fin 3, (G_p p₀).card = 3 := by by_contra! h4; have := h4 0; have := h4 1; have := h4 2; omega
      obtain ⟨p₁, hp1_ne, hp1_4⟩ : ∃ p₁ : Fin 3, p₁ ≠ p₀ ∧ (G_p p₁).card = 4 := by
        have hq1_v : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 := by fin_cases q₁ <;> simp
        have hq2_v : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 := by fin_cases q₂ <;> simp
        have hp₀_v : p₀ = 0 ∨ p₀ = 1 ∨ p₀ = 2 := by fin_cases p₀ <;> simp
        rcases hp₀_v with rfl | rfl | rfl <;> rcases hq1_v with rfl | rfl | rfl <;> rcases hq2_v with rfl | rfl | rfl <;>
          first | exact absurd rfl hq12 | (exfalso; omega) | exact ⟨1, by decide, by omega⟩ | exact ⟨2, by decide, by omega⟩ | exact ⟨0, by decide, by omega⟩
      have hli01 : LinearIndependent K ![b p₀, b p₁] := by
        rw [Fintype.linearIndependent_iff]; intro f hf i
        have hs : (∑ q : Fin 3, (if q = p₀ then f 0 else if q = p₁ then f 1 else 0) • b q) =
            ∑ k : Fin 2, f k • ![b p₀, b p₁] k := by
          have hp₀_v : p₀ = 0 ∨ p₀ = 1 ∨ p₀ = 2 := by fin_cases p₀ <;> simp
          have hp₁_v : p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2 := by fin_cases p₁ <;> simp
          rw [Fin.sum_univ_two, Fin.sum_univ_three]
          rcases hp₀_v with rfl | rfl | rfl <;> rcases hp₁_v with rfl | rfl | rfl <;>
            first | exact absurd rfl hp1_ne.symm | (simp; try exact add_comm _ _)
        have h0 := Fintype.linearIndependent_iff.mp hb_li (fun q => if q = p₀ then f 0 else if q = p₁ then f 1 else 0) (hs.trans hf)
        fin_cases i; simpa using h0 p₀; simpa [hp1_ne] using h0 p₁
      have hsup_t : ∀ p : Fin 3, Submodule.span K (Set.range (fun t : ↥(G_p p ∪ J_zero) => W_J t.1)) ≤
          Submodule.span K (Set.range (fun t : G_p p => W_J t.1)) ⊔ Submodule.span K {W_J t_star} := fun p => by
        rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
        rcases Finset.mem_union.mp t.2 with h1 | h2
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨t.1, h1⟩, rfl⟩)
        · have ht2 : t.1 = t_star := Finset.mem_singleton.mp (ht_star ▸ h2); dsimp only; rw [ht2]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      obtain ⟨w, hw_ne, hw_kill⟩ := one_jz_contradict_step1_w64 W_J (G_p p₀) (G_p p₁) t_star (b p₀) (b p₁) hli01
        ((hGp_dim1 p₀).trans (by omega)) ((hGp_dim1 p₁).trans (by omega)) ((hsub_Rb p₀).trans (hsup_t p₀)) ((hsub_Rb p₁).trans (hsup_t p₁))
      obtain ⟨b₀, b₁, hne0⟩ := h_P1 (A_b p₁).1 (A_b p₁).2 (hAb_ne p₁) w hw_ne
      exact hne0 (hw_kill _ (h_Trem_Gp p₁ (rowsB3W64 b₀ b₁)))
end RrefFiberLockW64
end MMRank.ExactAlgorithm
