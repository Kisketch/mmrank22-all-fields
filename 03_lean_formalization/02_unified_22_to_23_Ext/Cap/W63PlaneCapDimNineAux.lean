import Cap.W62PlaneCapSevenDefectAndNinePlaneH3

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section DimNineAuxW63

variable {K : Type uK} [Field K]

lemma rank_one_matrix_eq_vecMulVec_w63 (M : Matrix (Fin 3) (Fin 3) K)
    (hr : finrank K M.mulVecLin.range = 1) :
    ∃ (z y : Fin 3 → K), z ≠ 0 ∧ y ≠ 0 ∧ M = vecMulVec z y := by
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show M.mulVecLin.range ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hr; omega)
  have hsp : M.mulVecLin.range = Submodule.span K {z} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hr hz_mem hz_ne
  choose y hy using fun c : Fin 3 => Submodule.mem_span_singleton.mp
    (show M *ᵥ Pi.single c (1 : K) ∈ Submodule.span K {z} from
      hsp ▸ ⟨Pi.single c 1, rfl⟩)
  have hM : M = vecMulVec z y := Matrix.ext fun r c => by
    have hrc := congrFun (hy c) r
    have hlhs : (M.mulVecLin (Pi.single c (1 : K))) r = M r c := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change y c * z r = (M.mulVecLin (Pi.single c 1)) r at hrc
    rw [hlhs] at hrc; rw [← hrc, vecMulVec, Matrix.of_apply, mul_comm]
  have hy_ne : y ≠ 0 := fun h0 => hz_ne (by
    obtain ⟨v, hv⟩ := hz_mem
    rw [← hv]; change M *ᵥ v = 0; rw [hM, h0]
    ext r; simp [Matrix.mulVec, vecMulVec, dotProduct])
  exact ⟨z, y, hz_ne, hy_ne, hM⟩

lemma span_three_top_pick_basis_w63 {G : Type*} (z_dir : G → (Fin 3 → K))
    (htop : Submodule.span K (Set.range z_dir) = ⊤) :
    ∃ idx : Fin 3 → G, LinearIndependent K (fun k => z_dir (idx k)) := by
  have hex0 : ∃ i₀ : G, z_dir i₀ ≠ 0 := by
    by_contra! h0
    have hle : Submodule.span K (Set.range z_dir) ≤ ⊥ :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h0 i)
    rw [htop] at hle
    have hd := Submodule.finrank_mono hle
    rw [finrank_top, finrank_bot, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    omega
  obtain ⟨i₀, hi₀⟩ := hex0
  have hex1 : ∃ i₁ : G, z_dir i₁ ∉ Submodule.span K ({z_dir i₀} : Set (Fin 3 → K)) := by
    by_contra! h1
    have hle : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K {z_dir i₀} :=
      htop ▸ Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h1 i)
    have hd := Submodule.finrank_mono hle
    have hle1 : ({z_dir i₀} : Set (Fin 3 → K)) = Set.range ![z_dir i₀] := by ext v; simp
    have hs1 : finrank K (Submodule.span K ({z_dir i₀} : Set (Fin 3 → K))) ≤ 1 := by
      rw [hle1]; exact (finrank_range_le_card (R := K) ![z_dir i₀]).trans (by simp)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    omega
  obtain ⟨i₁, hi₁⟩ := hex1
  have hex2 : ∃ i₂ : G, z_dir i₂ ∉ Submodule.span K ({z_dir i₀, z_dir i₁} : Set (Fin 3 → K)) := by
    by_contra! h2
    have hle : (⊤ : Submodule K (Fin 3 → K)) ≤ Submodule.span K {z_dir i₀, z_dir i₁} :=
      htop ▸ Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h2 i)
    have hd := Submodule.finrank_mono hle
    have hle2 : ({z_dir i₀, z_dir i₁} : Set (Fin 3 → K)) = Set.range ![z_dir i₀, z_dir i₁] := by
      ext v; simp [or_comm]
    have hs2 : finrank K (Submodule.span K ({z_dir i₀, z_dir i₁} : Set (Fin 3 → K))) ≤ 2 := by
      rw [hle2]; exact (finrank_range_le_card (R := K) ![z_dir i₀, z_dir i₁]).trans (by simp)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
    omega
  obtain ⟨i₂, hi₂⟩ := hex2
  refine ⟨![i₀, i₁, i₂], ?_⟩
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hsum : (∑ k : Fin 3, f k • z_dir (![i₀, i₁, i₂] k)) =
      f 0 • z_dir i₀ + f 1 • z_dir i₁ + f 2 • z_dir i₂ := by simp [Fin.sum_univ_three]
  rw [hsum] at hf
  have hf2 : f 2 = 0 := by
    by_contra h2; apply hi₂
    have hm : (f 2)⁻¹ • (f 2 • z_dir i₂) ∈ Submodule.span K ({z_dir i₀, z_dir i₁} : Set (Fin 3 → K)) := by
      have hneg : f 2 • z_dir i₂ = -(f 0 • z_dir i₀ + f 1 • z_dir i₁) := eq_neg_of_add_eq_zero_right hf
      rw [hneg]; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
  rw [hf2, zero_smul, add_zero] at hf
  have hf1 : f 1 = 0 := by
    by_contra h1; apply hi₁
    have hm : (f 1)⁻¹ • (f 1 • z_dir i₁) ∈ Submodule.span K ({z_dir i₀} : Set (Fin 3 → K)) := by
      rw [eq_neg_of_add_eq_zero_right hf]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at hm
  rw [hf1, zero_smul, add_zero] at hf
  have hf0 : f 0 = 0 := by
    by_contra h0; apply hi₀
    have hz := congrArg (fun v => (f 0)⁻¹ • v) hf
    rwa [smul_smul, inv_mul_cancel₀ h0, one_smul, smul_zero] at hz
  intro k; fin_cases k <;> simp [hf0, hf1, hf2]

lemma linearIndependent_subset_matricesInto_card_le_w63 {G : Type*} [Fintype G]
    (B_vee : G → Matrix (Fin 3) (Fin 3) K) (hB_li : LinearIndependent K B_vee)
    (S : Set G) (W : Submodule K (Fin 3 → K))
    (hSW : ∀ i ∈ S, (B_vee i).transpose ∈ matricesInto (S := Fin 3) W) :
    S.ncard ≤ 3 * finrank K W := by
  have hliS : LinearIndependent K (fun i : S => (B_vee i.1).transpose) :=
    (hB_li.comp Subtype.val Subtype.val_injective).map'
      (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
      (LinearMap.ker_eq_bot.mpr Matrix.transpose_injective)
  have hle : Submodule.span K (Set.range (fun i : S => (B_vee i.1).transpose)) ≤
      matricesInto (S := Fin 3) W :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hSW i.1 i.2)
  have hd := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hliS, Set.fintypeCard_eq_ncard, finrank_matricesInto,
    Fintype.card_fin] at hd
  exact hd

lemma plane_twoByThree_dim_four_or_five_false_at_nine_w63 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G : Set I) (L_F : Matrix (Fin 3) (Fin 2) K) (R_F : Matrix (Fin 2) (Fin 3) K)
    (T_bar : Submodule K (Matrix (Fin 2) (Fin 3) K))
    (hG_le : G.ncard ≤ 6 + finrank K T_bar)
    (hdim : finrank K T_bar = 5 ∨ finrank K T_bar = 4)
    (hform : ∀ C_bar ∈ T_bar, ∀ (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
      trace (C_bar * B * A_bar) = ∑ i : G,
        (trace ((R_F * alg.U i.1) * A_bar) * trace (alg.V i.1 * B)) * trace ((alg.W i.1 * L_F) * C_bar)) :
    False := by
  classical
  let pairH : Matrix (Fin 3) (Fin 2) K →ₗ[K] (T_bar →ₗ[K] K) := {
    toFun := fun H => { toFun := fun C => trace (H * C.1), map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by simp }
    map_add' := fun _ _ => by ext C; simp [Matrix.add_mul, trace_add]
    map_smul' := fun _ _ => by ext C; simp }
  rcases hdim with h5 | h4
  · have hker_pos : 0 < finrank K pairH.ker := by
      have hd := pairH.finrank_range_add_finrank_ker
      have hr : finrank K pairH.range ≤ finrank K (Module.Dual K ↥T_bar) := Submodule.finrank_le _
      rw [Subspace.dual_finrank_eq, h5] at hr
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
      omega
    obtain ⟨H, hHker, hHne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show pairH.ker ≠ ⊥ from fun hz => by rw [hz, finrank_bot] at hker_pos; omega)
    let annH : Submodule K (Matrix (Fin 2) (Fin 3) K) := {
      carrier := {C | trace (H * C) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by change trace (H * (a + b)) = 0; rw [Matrix.mul_add, trace_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha => by change trace (H * (r • a)) = 0; rw [Matrix.mul_smul, trace_smul, ha, smul_zero] }
    have hann_dim : finrank K annH = 5 := by
      let fH : Matrix (Fin 2) (Fin 3) K →ₗ[K] K := {
        toFun := fun C => trace (H * C)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      obtain ⟨p, q, hpq⟩ : ∃ p q, H p q ≠ 0 := by by_contra! hz; exact hHne (Matrix.ext hz)
      have hsurj : Function.Surjective fH := fun c => ⟨(c * (H p q)⁻¹) • Matrix.single q p (1 : K), by
        change trace (H * ((c * (H p q)⁻¹) • Matrix.single q p (1 : K))) = c
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.trace_mul_single, MulOpposite.op_one, one_smul, mul_assoc, inv_mul_cancel₀ hpq, mul_one]⟩
      have hd := fH.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self, Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
      change 1 + finrank K annH = 2 * 3 * 1 at hd; omega
    have hT_eq_ann : T_bar = annH := Submodule.eq_of_le_of_finrank_eq
      (fun C hC => by change trace (H * C) = 0; exact congrArg (fun f : ↥T_bar →ₗ[K] K => f ⟨C, hC⟩) (LinearMap.mem_ker.mp hHker))
      (by omega)
    obtain ⟨R, L, hnorm⟩ := three_by_two_matrix_rank_normal_form_w62 H hHne
    let Rm : Matrix (Fin 3) (Fin 3) K := ↑R
    let Rmi : Matrix (Fin 3) (Fin 3) K := ↑(R⁻¹)
    let Lm : Matrix (Fin 2) (Fin 2) K := ↑L
    let Lmi : Matrix (Fin 2) (Fin 2) K := ↑(L⁻¹)
    have hRRi : Rm * Rmi = 1 := Units.mul_inv R
    have hLiL : Lmi * Lm = 1 := Units.inv_mul L
    have hform_norm : ∀ C' : Matrix (Fin 2) (Fin 3) K,
        trace ((Rm * H * Lm) * C') = 0 →
        ∀ (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
          trace (C' * B * A_bar) = ∑ i : G,
            (trace ((Lmi * R_F * alg.U i.1) * A_bar) * trace ((alg.V i.1 * Rmi) * B)) *
              trace ((Rm * alg.W i.1 * L_F * Lm) * C') := by
      intro C' hC' B A_bar
      have htrT : Lm * C' * Rm ∈ T_bar := by
        rw [hT_eq_ann]; change trace (H * (Lm * C' * Rm)) = 0
        calc trace (H * (Lm * C' * Rm)) = trace ((H * Lm * C') * Rm) := by simp only [Matrix.mul_assoc]
          _ = trace (Rm * (H * Lm * C')) := trace_mul_comm _ _
          _ = trace ((Rm * H * Lm) * C') := by simp only [Matrix.mul_assoc]
          _ = 0 := hC'
      have ht := hform (Lm * C' * Rm) htrT (Rmi * B) (A_bar * Lmi)
      have htrL : trace ((Lm * C' * Rm) * (Rmi * B) * (A_bar * Lmi)) = trace (C' * B * A_bar) := by
        calc trace ((Lm * C' * Rm) * (Rmi * B) * (A_bar * Lmi))
            = trace (Lm * ((C' * (Rm * Rmi) * B * A_bar) * Lmi)) := by simp only [Matrix.mul_assoc]
          _ = trace (((C' * B * A_bar) * Lmi) * Lm) := by rw [hRRi, Matrix.mul_one, trace_mul_comm]
          _ = trace (C' * B * A_bar) := by rw [Matrix.mul_assoc, hLiL, Matrix.mul_one]
      rw [htrL] at ht; rw [ht]; refine Finset.sum_congr rfl (fun i _ => ?_)
      have hU : trace ((R_F * alg.U i.1) * (A_bar * Lmi)) = trace ((Lmi * R_F * alg.U i.1) * A_bar) := by
        calc trace ((R_F * alg.U i.1) * (A_bar * Lmi))
            = trace (((R_F * alg.U i.1) * A_bar) * Lmi) := by simp only [Matrix.mul_assoc]
          _ = trace (Lmi * ((R_F * alg.U i.1) * A_bar)) := trace_mul_comm _ _
          _ = trace ((Lmi * R_F * alg.U i.1) * A_bar) := by simp only [Matrix.mul_assoc]
      have hW : trace ((alg.W i.1 * L_F) * (Lm * C' * Rm)) = trace ((Rm * alg.W i.1 * L_F * Lm) * C') := by
        calc trace ((alg.W i.1 * L_F) * (Lm * C' * Rm)) = trace (((alg.W i.1 * L_F * Lm) * C') * Rm) := by simp only [Matrix.mul_assoc]
          _ = trace (Rm * ((alg.W i.1 * L_F * Lm) * C')) := trace_mul_comm _ _
          _ = trace ((Rm * alg.W i.1 * L_F * Lm) * C') := by simp only [Matrix.mul_assoc]
      rw [hU, ← Matrix.mul_assoc (alg.V i.1) Rmi B, hW]
    rcases hnorm with hnorm1 | hnorm2
    · let B_pair : (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 3) K := {
        toFun := fun p => Matrix.of (fun r c => if r = 0 then p.2 c else p.1 ⟨r.1 - 1, by omega⟩ c)
        map_add' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp }
      let a_sub : G → (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun p => trace ((alg.V i.1 * Rmi) * B_pair p)
        map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [trace_smul] }
      obtain ⟨G_kill, L_sub, hGk_card, hGk_kill⟩ := MMRank.exists_linear_substitution a_sub (fun b₀ hb₀ => by
        ext c; have htr0 : trace ((Matrix.single 1 0 (1 : K) : Matrix (Fin 2) (Fin 3) K) * B_pair (0, b₀) * Matrix.single c 1 (1 : K)) = b₀ c := by
          simp [Matrix.trace, B_pair]
        rw [← htr0, hform_norm (Matrix.single 1 0 (1 : K)) (by rw [hnorm1]; simp) (B_pair (0, b₀)) (Matrix.single c 1 (1 : K))]
        exact Finset.sum_eq_zero (fun i _ => by rw [show trace ((alg.V i.1 * Rmi) * B_pair (0, b₀)) = 0 from hb₀ i, mul_zero, zero_mul]))
      let G' := (G_killᶜ : Set G)
      have hG'_card : Fintype.card G' = G.ncard - 3 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hGk_card
        rw [compl_ncard_sub_three_w62 hGk_card, Set.fintypeCard_eq_ncard]
      let E_col : Matrix (Fin 2) (Fin 3) K := Matrix.of (fun i j => if j.1 = i.1 + 1 then 1 else 0)
      choose U' hU' using fun i : G' => trace_repr_w62 {
        toFun := fun A_bar : Matrix (Fin 3) (Fin 2) K => trace ((Lmi * R_F * alg.U i.1.1) * A_bar)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      choose V' hV' using fun i : G' => trace_repr_w62 ((a_sub i.1).comp (LinearMap.prod LinearMap.id L_sub))
      choose W' hW' using fun i : G' => trace_repr_w62 {
        toFun := fun C22 : Matrix (Fin 2) (Fin 2) K => trace ((Rm * alg.W i.1.1 * L_F * Lm) * (C22 * E_col))
        map_add' := fun _ _ => by simp [Matrix.add_mul, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [Matrix.smul_mul] }
      let alg232 : ExactAlgorithm K (Fin 2) (Fin 3) (Fin 2) G' := {
        U := U', V := V', W := W'
        exact_formula := (Coefficients.isExact_iff_traceIdentity _).mpr (fun A_bar B₀ C22 => by
          have hC0 : trace ((Rm * H * Lm) * (C22 * E_col)) = 0 := by
            change trace (((↑R : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K)) * (C22 * E_col)) = 0
            rw [hnorm1]; simp [Matrix.trace, Matrix.mul_apply, E_col, Matrix.single_apply]
          have hEB : E_col * B_pair (B₀, L_sub B₀) = B₀ := by ext i c; fin_cases i <;> simp [E_col, B_pair, Matrix.mul_apply, Fin.sum_univ_three]
          have htr := hform_norm (C22 * E_col) hC0 (B_pair (B₀, L_sub B₀)) A_bar
          rw [Matrix.mul_assoc C22, hEB] at htr; rw [htr]; apply Finset.sum_congr_set G' _ _
          · intro i hx
            have hu := hU' ⟨i, hx⟩ A_bar; have hv := hV' ⟨i, hx⟩ B₀; have hw := hW' ⟨i, hx⟩ C22
            dsimp only [LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.id_apply, LinearMap.coe_mk] at hu hv hw
            rw [← hu, ← hv, ← hw]; rfl
          · intro i hi
            have hk : trace ((alg.V i * Rmi) * B_pair (B₀, L_sub B₀)) = 0 := hGk_kill i (Set.notMem_compl_iff.mp hi) B₀
            rw [hk, mul_zero, zero_mul]) }
      have hb := alg232.rotate.rotate.length_bound_two_by_two (by decide) (by decide)
      simp only [Fintype.card_fin, hG'_card] at hb; omega
    · let B_pair2 : (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 3) K := {
        toFun := fun p => Matrix.of (fun r c => if hr : r.1 < 2 then p.1 ⟨r.1, hr⟩ c else p.2 c)
        map_add' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp }
      let a_sub : G → (Matrix (Fin 2) (Fin 3) K × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun p => trace ((alg.V i.1 * Rmi) * B_pair2 p)
        map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [trace_smul] }
      obtain ⟨G_kill, L_sub, hGk_card, hGk_kill⟩ := MMRank.exists_linear_substitution a_sub (fun b₂ hb₂ => by
        ext c; have htr0 : trace ((Matrix.single 0 2 (1 : K) : Matrix (Fin 2) (Fin 3) K) * B_pair2 (0, b₂) * Matrix.single c 0 (1 : K)) = b₂ c := by
          simp [Matrix.trace, B_pair2]
        rw [← htr0, hform_norm (Matrix.single 0 2 (1 : K)) (by rw [hnorm2]; simp [Matrix.trace_mul_single]) (B_pair2 (0, b₂)) (Matrix.single c 0 (1 : K))]
        exact Finset.sum_eq_zero (fun i _ => by rw [show trace ((alg.V i.1 * Rmi) * B_pair2 (0, b₂)) = 0 from hb₂ i, mul_zero, zero_mul]))
      let G' := (G_killᶜ : Set G)
      have hG'_card : Fintype.card G' = G.ncard - 3 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hGk_card
        rw [compl_ncard_sub_three_w62 hGk_card, Set.fintypeCard_eq_ncard]
      let E_inc : Matrix (Fin 2) (Fin 3) K := Matrix.of (fun i j => if i.1 = j.1 then 1 else 0)
      let t3 : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![Matrix.single 0 0 1 - Matrix.single 1 1 1, Matrix.single 1 0 1, Matrix.single 0 1 1]
      let M_of : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] Matrix (Fin 2) (Fin 3) K := {
        toFun := fun p => Matrix.of (fun r c => if r = 0 then p.1 c else p.2 c)
        map_add' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext r c; dsimp; split_ifs <;> simp }
      let a_in : G' → ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] K := fun i =>
        (a_sub i.1).comp (LinearMap.prod M_of (L_sub.comp M_of))
      let b_in : G' → ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun q => trace ((Lmi * R_F * alg.U i.1.1) * pairCols q)
        map_add' := fun _ _ => by simp only [LinearMap.map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp only [LinearMap.map_smul, Matrix.mul_smul, trace_smul]; rfl }
      have hb_lower := MMRank.partial_twoByTwo_nonsingular_lower a_in b_in
        (fun i k => trace ((Rm * alg.W i.1.1 * L_F * Lm) * (t3 k * E_inc))) (fun x y u v => by
        funext k; let B₀ : Matrix (Fin 2) (Fin 3) K := M_of (x, y)
        have hEB : E_inc * B_pair2 (B₀, L_sub B₀) = pairRows (x, y) := by
          ext r c; fin_cases r <;> simp [E_inc, B_pair2, B₀, M_of, Matrix.mul_apply, Fin.sum_univ_three]
        have hC0 : trace ((Rm * H * Lm) * (t3 k * E_inc)) = 0 := by
          change trace (((↑R : Matrix (Fin 3) (Fin 3) K) * H * (↑L : Matrix (Fin 2) (Fin 2) K)) * (t3 k * E_inc)) = 0
          rw [hnorm2]; fin_cases k <;> simp [t3, E_inc, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.single_apply]
        have htr := hform_norm (t3 k * E_inc) hC0 (B_pair2 (B₀, L_sub B₀)) (pairCols (u, v))
        rw [Matrix.mul_assoc (t3 k) E_inc, hEB, Matrix.mul_assoc (t3 k), pairRows_mul_pairCols] at htr
        have hlhs : trace (t3 k * !![x ⬝ᵥ u, x ⬝ᵥ v; y ⬝ᵥ u, y ⬝ᵥ v]) = ![x ⬝ᵥ u - y ⬝ᵥ v, x ⬝ᵥ v, y ⬝ᵥ u] k := by
          fin_cases k <;> simp [t3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, sub_eq_add_neg]
        rw [← hlhs, htr, Finset.sum_apply]; apply Finset.sum_congr_set G' _ _
        · intro i hx
          rw [show (a_in ⟨i, hx⟩) (x, y) = trace ((alg.V i * Rmi) * B_pair2 (B₀, L_sub B₀)) from rfl,
            show (b_in ⟨i, hx⟩) (u, v) = trace ((Lmi * R_F * alg.U i) * pairCols (u, v)) from rfl]
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        · intro i hi
          have hk : trace ((alg.V i * Rmi) * B_pair2 (B₀, L_sub B₀)) = 0 := hGk_kill i (Set.notMem_compl_iff.mp hi) B₀
          rw [hk, mul_zero, zero_mul])
      simp only [Fintype.card_fin, hG'_card] at hb_lower; omega
  · by_cases hex_surj : ∃ M : Matrix (Fin 3) (Fin 2) K, Function.Surjective (fun C : T_bar => C.1 * M)
    · obtain ⟨M, hM⟩ := hex_surj
      let fM : T_bar →ₗ[K] Matrix (Fin 2) (Fin 2) K := {
        toFun := fun C => C.1 * M
        map_add' := fun _ _ => by simp [Matrix.add_mul]
        map_smul' := fun _ _ => by simp }
      have hdim_eq : finrank K T_bar = finrank K (Matrix (Fin 2) (Fin 2) K) := by
        rw [h4, Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one]
      let eM := LinearEquiv.ofBijective fM ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hM, hM⟩
      choose W' hW' using fun i : G => trace_repr_w62 (({
        toFun := fun C : Matrix (Fin 2) (Fin 3) K => trace ((alg.W i.1 * L_F) * C)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp } : Matrix (Fin 2) (Fin 3) K →ₗ[K] K).comp (T_bar.subtype.comp eM.symm.toLinearMap))
      choose U' hU' using fun i : G => trace_repr_w62 {
        toFun := fun A_bar : Matrix (Fin 3) (Fin 2) K => trace ((R_F * alg.U i.1) * A_bar)
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      choose V' hV' using fun i : G => trace_repr_w62 {
        toFun := fun B₀ : Matrix (Fin 2) (Fin 3) K => trace (alg.V i.1 * (M * B₀))
        map_add' := fun _ _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp }
      let alg232 : ExactAlgorithm K (Fin 2) (Fin 3) (Fin 2) G := {
        U := U', V := V', W := W'
        exact_formula := (Coefficients.isExact_iff_traceIdentity _).mpr (fun A_bar B₀ C22 => by
          have htr := hform (eM.symm C22).1 (eM.symm C22).2 (M * B₀) A_bar
          rw [← Matrix.mul_assoc (eM.symm C22).1 M B₀, show (eM.symm C22).1 * M = C22 from eM.apply_symm_apply C22] at htr
          rw [htr]; refine Finset.sum_congr rfl (fun i _ => ?_); rw [← hU' i A_bar, ← hV' i B₀, ← hW' i C22]; simp) }
      have hb := alg232.rotate.rotate.length_bound_two_by_two (by decide) (by decide)
      simp only [Fintype.card_fin, Set.fintypeCard_eq_ncard] at hb; omega
    · have hker_ge2 : 2 ≤ finrank K pairH.ker := by
        have hd := pairH.finrank_range_add_finrank_ker
        have hr : finrank K pairH.range ≤ finrank K (Module.Dual K ↥T_bar) := Submodule.finrank_le _
        rw [Subspace.dual_finrank_eq, h4] at hr
        rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
        omega
      obtain ⟨Hvec, hHli⟩ := exists_linearIndependent_of_le_finrank hker_ge2
      let H₁ := (Hvec 0).1; let H₂ := (Hvec 1).1
      have hH_li : LinearIndependent K ![H₁, H₂] := by
        have heq : (![H₁, H₂] : Fin 2 → Matrix (Fin 3) (Fin 2) K) = fun k => (Hvec k).1 := by
          ext k i j; fin_cases k <;> rfl
        rw [heq]; exact hHli.map' pairH.ker.subtype (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
      have hT_ann : ∀ C ∈ T_bar, trace (H₁ * C) = 0 ∧ trace (H₂ * C) = 0 := fun C hC =>
        ⟨congrArg (fun f : ↥T_bar →ₗ[K] K => f ⟨C, hC⟩) (LinearMap.mem_ker.mp (Hvec 0).2),
         congrArg (fun f : ↥T_bar →ₗ[K] K => f ⟨C, hC⟩) (LinearMap.mem_ker.mp (Hvec 1).2)⟩
      let eval2 : Matrix (Fin 2) (Fin 3) K →ₗ[K] (Fin 2 → K) := {
        toFun := fun C => ![trace (H₁ * C), trace (H₂ * C)]
        map_add' := fun _ _ => by ext k; fin_cases k <;> simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by ext k; fin_cases k <;> simp }
      have heval2_surj : Function.Surjective eval2 := by
        rw [← LinearMap.range_eq_top]; by_contra hnt
        have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hnt)
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
        have horth_pos : 0 < finrank K (coordinateOrthogonal eval2.range) := by rw [finrank_coordinateOrthogonal, Fintype.card_fin]; omega
        obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show coordinateOrthogonal eval2.range ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at horth_pos; omega)
        have hcomb : α 0 • H₁ + α 1 • H₂ = 0 := Matrix.ext fun p q => by
          have hdot := hα_mem (eval2 (Matrix.single q p (1 : K))) ⟨Matrix.single q p (1 : K), rfl⟩
          change (eval2 (Matrix.single q p (1 : K))) ⬝ᵥ α = 0 at hdot
          simpa [eval2, dotProduct, Fin.sum_univ_two, Matrix.trace_mul_single, MulOpposite.op_one, mul_comm] using hdot
        exact hα_ne (funext fun k => by have := LinearIndependent.pair_iff.mp hH_li (α 0) (α 1) hcomb; fin_cases k <;> simp [this.1, this.2])
      have hT_eq_ann2 : T_bar = eval2.ker := by
        have hle : T_bar ≤ eval2.ker := fun C hC => by ext k; fin_cases k <;> [exact (hT_ann C hC).1; exact (hT_ann C hC).2]
        have hd := eval2.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr heval2_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
          Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at hd
        exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
      have hdep : ∀ w : Fin 3 → K, ¬ LinearIndependent K ![w ᵥ* H₁, w ᵥ* H₂] := fun w hli_w => by
        have hw_ne : w ≠ 0 := fun hz => by simpa [hz] using hli_w.ne_zero 0
        have hw_dim : finrank K (coordinateHyperplane w) = 2 := by have hh := finrank_coordinateHyperplane_add_one w hw_ne; rw [Fintype.card_fin] at hh; omega
        let bW := Module.finBasisOfFinrankEq K (coordinateHyperplane w) hw_dim
        let M : Matrix (Fin 3) (Fin 2) K := Matrix.of (fun r c => (bW c).1 r)
        let fM : T_bar →ₗ[K] Matrix (Fin 2) (Fin 2) K := {
          toFun := fun C => C.1 * M
          map_add' := fun _ _ => by simp [Matrix.add_mul]
          map_smul' := fun _ _ => by simp }
        have hnot_inj : ¬ Function.Injective fM := fun hi => hex_surj ⟨M, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [h4, Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one])).mp hi)⟩
        obtain ⟨⟨C₀, hC₀_T⟩, hC₀_ker, hC₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show fM.ker ≠ ⊥ from fun hb => hnot_inj (LinearMap.ker_eq_bot.mp hb))
        have hC₀_row : ∀ p : Fin 2, C₀ p ∈ coordinateOrthogonal (coordinateHyperplane w) := fun p v hv => by
          have hCM : C₀ * M = 0 := LinearMap.mem_ker.mp hC₀_ker
          have hv_eq : v = ∑ j : Fin 2, bW.repr ⟨v, hv⟩ j • (bW j).1 := (congrArg Subtype.val (bW.sum_repr ⟨v, hv⟩)).symm
          change v ⬝ᵥ C₀ p = 0; rw [hv_eq, sum_dotProduct]; apply Finset.sum_eq_zero; intro j _
          have hj := congrFun (congrFun hCM p) j; simp only [Matrix.mul_apply, M, Matrix.of_apply, Matrix.zero_apply] at hj
          rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, show C₀ p ⬝ᵥ (bW j).1 = 0 from hj, mul_zero]
        have horth_w : coordinateOrthogonal (coordinateHyperplane w) = Submodule.span K {w} := (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by intro u hu; rw [Set.mem_singleton_iff] at hu; rw [hu]; intro v hv; change v ⬝ᵥ w = 0; rw [dotProduct_comm]; exact hv))
          (by rw [finrank_span_singleton hw_ne, finrank_coordinateOrthogonal, hw_dim, Fintype.card_fin])).symm
        choose f hf using fun p : Fin 2 => Submodule.mem_span_singleton.mp (horth_w ▸ hC₀_row p)
        have hf_ne : f ≠ 0 := fun hz => hC₀_ne (Subtype.ext (Matrix.ext fun p r => by
          change C₀ p r = 0; rw [← congrFun (hf p) r, congrFun hz p, Pi.zero_apply, zero_smul, Pi.zero_apply]))
        have htr_eq : ∀ H : Matrix (Fin 3) (Fin 2) K, trace (H * vecMulVec f w) = (w ᵥ* H) ⬝ᵥ f := fun H => by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct, Matrix.vecMul]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun p _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun q _ => by ring))
        obtain ⟨h1, h2⟩ := hT_ann C₀ hC₀_T
        rw [show C₀ = vecMulVec f w from Matrix.ext fun p r => (congrFun (hf p) r).symm] at h1 h2
        rw [htr_eq] at h1; rw [htr_eq] at h2
        have h2d : Submodule.span K ({w ᵥ* H₁, w ᵥ* H₂} : Set (Fin 2 → K)) ≤ coordinateHyperplane f := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;>
            [exact (by change f ⬝ᵥ (w ᵥ* H₁) = 0; rw [dotProduct_comm]; exact h1);
             exact (by change f ⬝ᵥ (w ᵥ* H₂) = 0; rw [dotProduct_comm]; exact h2)]
        have hdim2 := Submodule.finrank_mono h2d
        have hr : Set.range (![w ᵥ* H₁, w ᵥ* H₂] : Fin 2 → Fin 2 → K) = {w ᵥ* H₁, w ᵥ* H₂} := by ext v; simp [or_comm]
        rw [← hr, finrank_span_eq_card hli_w, Fintype.card_fin] at hdim2
        have hf_dim := finrank_coordinateHyperplane_add_one f hf_ne; rw [Fintype.card_fin] at hf_dim; omega
      obtain ⟨u₀, v₁, v₂, hu₀, hH1_eq, hH2_eq⟩ := two_by_three_dependent_cols_common_image_w62 H₁ H₂ hH_li hdep
      have hf0_dim : finrank K (coordinateHyperplane u₀) = 1 := by have hh := finrank_coordinateHyperplane_add_one u₀ hu₀; rw [Fintype.card_fin] at hh; omega
      obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show coordinateHyperplane u₀ ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hf0_dim; omega)
      obtain ⟨f₁, hf₁_dot⟩ := exists_dotProduct_eq_one u₀ hu₀
      have hf0_dot : f₀ ⬝ᵥ u₀ = 0 := by rw [dotProduct_comm]; exact hf₀_mem
      have hfz_mem : ∀ z : Fin 3 → K, vecMulVec f₀ z ∈ T_bar := fun z => by
        rw [hT_eq_ann2]; ext k
        have htr : ∀ v : Fin 3 → K, trace (vecMulVec v u₀ * vecMulVec f₀ z) = 0 := fun v => by
          have : trace (vecMulVec v u₀ * vecMulVec f₀ z) = (f₀ ⬝ᵥ u₀) * (v ⬝ᵥ z) := by
            simp [Matrix.trace, Matrix.mul_apply, vecMulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]; ring
          rw [this, hf0_dot, zero_mul]
        fin_cases k
        · change trace (H₁ * vecMulVec f₀ z) = 0; rw [hH1_eq]; exact htr v₁
        · change trace (H₂ * vecMulVec f₀ z) = 0; rw [hH2_eq]; exact htr v₂
      let span0 : Submodule K (Matrix (Fin 2) (Fin 3) K) := Submodule.span K (Set.range (fun z : Fin 3 → K => vecMulVec f₀ z))
      have hspan0_dim : finrank K span0 ≤ 3 := by
        let g : (Fin 3 → K) →ₗ[K] Matrix (Fin 2) (Fin 3) K := {
          toFun := fun z => vecMulVec f₀ z, map_add' := fun _ _ => by ext p q; simp [vecMulVec, mul_add], map_smul' := fun _ _ => by ext p q; simp [vecMulVec, mul_left_comm] }
        have hr : span0 ≤ g.range := Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact ⟨z, rfl⟩)
        exact (Submodule.finrank_mono hr).trans (by have := g.finrank_range_le; rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this; exact this)
      have hnot_le : ¬ T_bar ≤ span0 := fun hle => by have := Submodule.finrank_mono hle; omega
      obtain ⟨C₁, hC₁_T, hC₁_not⟩ : ∃ C₁ ∈ T_bar, C₁ ∉ span0 := by
        by_contra! hall; exact hnot_le hall
      have hli_f : LinearIndependent K ![f₀, f₁] := by
        have hf₁_ne : f₁ ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0) (by simp [hz] at hf₁_dot)
        rw [linearIndependent_fin2]; refine ⟨hf₁_ne, fun c hc => ?_⟩
        dsimp at hc
        have h0 := congrArg (fun v => v ⬝ᵥ u₀) hc
        rw [smul_dotProduct, smul_eq_mul, hf₁_dot, mul_one, hf0_dot] at h0
        exact hf₀_ne (by rw [← hc, h0, zero_smul])
      let M2 : Matrix (Fin 2) (Fin 2) K := Matrix.of (fun r c => ![f₀, f₁] c r)
      have hdet2 : M2.det ≠ 0 := fun hdz => by
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdz
        have h01 := LinearIndependent.pair_iff.mp hli_f (v 0) (v 1) (by
          ext r; simpa [M2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun hv0 r)
        exact hv_ne (funext fun k => by fin_cases k <;> [exact h01.1; exact h01.2])
      let L2 : Matrix (Fin 2) (Fin 2) K := M2⁻¹
      have hL2M2 : L2 * M2 = 1 := Matrix.nonsing_inv_mul M2 (isUnit_iff_ne_zero.mpr hdet2)
      have hM2L2 : M2 * L2 = 1 := Matrix.mul_nonsing_inv M2 (isUnit_iff_ne_zero.mpr hdet2)
      let z_a : Fin 3 → K := fun j => (L2 * C₁) 0 j; let z₀ : Fin 3 → K := fun j => (L2 * C₁) 1 j
      have hC₁_decomp : C₁ = vecMulVec f₀ z_a + vecMulVec f₁ z₀ := by
        have h1 : M2 * (L2 * C₁) = C₁ := by rw [← Matrix.mul_assoc, hM2L2, Matrix.one_mul]
        rw [← h1]; ext p j; simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, z_a, z₀, M2]
      have hz₀_ne : z₀ ≠ 0 := fun hz => by
        have hz0 : vecMulVec f₁ (0 : Fin 3 → K) = 0 := by ext p q; simp [vecMulVec]
        apply hC₁_not; rw [hC₁_decomp, hz, hz0, add_zero]; exact Submodule.subset_span ⟨z_a, rfl⟩
      have hfz₀_mem : vecMulVec f₁ z₀ ∈ T_bar := by
        have := T_bar.sub_mem hC₁_T (hfz_mem z_a); rwa [hC₁_decomp, add_sub_cancel_left] at this
      let A_pair : ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] Matrix (Fin 3) (Fin 2) K := {
        toFun := fun p => vecMulVec p.1 (fun k => L2 0 k) + vecMulVec p.2 (fun k => L2 1 k)
        map_add' := fun _ _ => by ext r c; simp [vecMulVec]; ring
        map_smul' := fun _ _ => by ext r c; simp [vecMulVec]; ring }
      have hAp_mul : ∀ p : (Fin 3 → K) × (Fin 3 → K), A_pair p *ᵥ f₀ = p.1 ∧ A_pair p *ᵥ f₁ = p.2 := fun p => by
        constructor <;> ext r
        · have h0 : (A_pair p *ᵥ f₀) r = p.1 r * (L2 * M2) 0 0 + p.2 r * (L2 * M2) 1 0 := by
            simp [A_pair, Matrix.mulVec, vecMulVec, dotProduct, Matrix.mul_apply, M2, Fin.sum_univ_two]; ring
          rw [h0, hL2M2]; simp
        · have h0 : (A_pair p *ᵥ f₁) r = p.1 r * (L2 * M2) 0 1 + p.2 r * (L2 * M2) 1 1 := by
            simp [A_pair, Matrix.mulVec, vecMulVec, dotProduct, Matrix.mul_apply, M2, Fin.sum_univ_two]; ring
          rw [h0, hL2M2]; simp
      let a_sub : G → ((Fin 3 → K) × (Fin 3 → K)) →ₗ[K] K := fun i => {
        toFun := fun p => trace ((R_F * alg.U i.1) * A_pair p)
        map_add' := fun _ _ => by simp [map_add, Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => by simp [map_smul, Matrix.mul_smul, trace_smul] }
      have htr_vec : ∀ (f : Fin 2 → K) (z : Fin 3 → K) (B : Matrix (Fin 3) (Fin 3) K) (A_bar : Matrix (Fin 3) (Fin 2) K),
          trace (vecMulVec f z * B * A_bar) = z ⬝ᵥ (B *ᵥ (A_bar *ᵥ f)) := fun f z B A_bar => by
        simp [Matrix.trace, Matrix.mul_apply, vecMulVec, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three]; ring
      obtain ⟨G_kill, L_sub, hGk_card, hGk_kill⟩ := MMRank.exists_linear_substitution a_sub (fun a₁ ha₁ => by
        obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hz₀_ne; ext c
        have htr := hform (vecMulVec f₁ z₀) hfz₀_mem (Matrix.single r₀ c (1 : K)) (A_pair (0, a₁))
        rw [htr_vec, (hAp_mul (0, a₁)).2] at htr
        have hlhs : z₀ ⬝ᵥ (Matrix.single r₀ c (1 : K) *ᵥ a₁) = z₀ r₀ * a₁ c := by
          rw [dotProduct]; simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hr; simp [hr.symm]
          · intro h; exact False.elim (h (Finset.mem_univ r₀))
        rw [hlhs] at htr
        have hzr : z₀ r₀ * a₁ c = 0 := htr.trans (Finset.sum_eq_zero (fun i _ => by
          rw [show trace ((R_F * alg.U i.1) * A_pair (0, a₁)) = 0 from ha₁ i, zero_mul, zero_mul]))
        exact (mul_eq_zero.mp hzr).resolve_left hr₀)
      let G' := (G_killᶜ : Set G)
      have hG'_card : Fintype.card G' = G.ncard - 3 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hGk_card
        rw [compl_ncard_sub_three_w62 hGk_card, Set.fintypeCard_eq_ncard]
      let phiB : Matrix (Fin 3) (Fin 3) K →ₗ[K] (G' → K) := {
        toFun := fun B i => trace (alg.V i.1.1 * B), map_add' := fun _ _ => by ext i; simp [Matrix.mul_add, trace_add], map_smul' := fun _ _ => by ext i; simp }
      have hphiB_inj : Function.Injective phiB := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro B hBker; ext r c
        have htr := hform (vecMulVec f₀ (Pi.single r 1)) (hfz_mem (Pi.single r 1)) B (A_pair (Pi.single c 1, L_sub (Pi.single c 1)))
        rw [htr_vec, (hAp_mul _).1] at htr
        have hlhs : (Pi.single r (1 : K)) ⬝ᵥ (B *ᵥ Pi.single c 1) = B r c := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [hlhs] at htr; rw [htr]; apply Finset.sum_eq_zero; intro i _
        by_cases hi : i ∈ G_kill
        · rw [show trace ((R_F * alg.U i.1) * A_pair (Pi.single c 1, L_sub (Pi.single c 1))) = 0 from hGk_kill i hi (Pi.single c 1),
            zero_mul, zero_mul]
        · have hb := congrFun (LinearMap.mem_ker.mp hBker) ⟨i, hi⟩; change trace (alg.V i.1 * B) = 0 at hb; rw [hb, mul_zero, zero_mul]
      have hdim9 := LinearMap.finrank_le_finrank_of_injective hphiB_inj
      rw [Module.finrank_matrix, finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, mul_one, hG'_card] at hdim9
      omega

lemma nine_plane_dim_le_three_aux_w63 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9) (hT_ge4 : 4 ≤ finrank K (alg.toCoefficients.supportedTests G)) :
    False := by
  classical
  let T := alg.toCoefficients.supportedTests G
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
  have hTbar_ge4 : 4 ≤ finrank K T_bar := by
    change finrank K T_bar = finrank K (alg.toCoefficients.supportedTests G) at hTbar_dim; omega
  have hTbar_le6 : finrank K T_bar ≤ 6 := by
    have := Submodule.finrank_le T_bar; rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Fintype.card_fin] at this; omega
  have hG_le : G.ncard ≤ 6 + finrank K T_bar := by omega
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
    simp only [Fintype.card_fin, Set.fintypeCard_eq_ncard, hG9] at hb; omega
  · exact plane_twoByThree_dim_four_or_five_false_at_nine_w63 alg G L_F R_F T_bar hG_le h45 hform

private theorem eval_surj_w63 (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k X] [FiniteDimensional k Y]
    (f : X →ₗ[k] Y) (h : finrank k X = finrank k Y)
    (hzero : ∀ x, f x = 0 → x = 0) : Function.Surjective f := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp
  intro x y he
  exact sub_eq_zero.mp (hzero (x - y) (by rw [map_sub, he, sub_self]))

set_option maxHeartbeats 600000 in
private lemma eval_two_w63 (T : Submodule K (Matrix (Fin 3) (Fin 3) K))
    (F W : Submodule K (Fin 3 → K)) (P : Submodule K T)
    (hF : finrank K F = 2) (hW2 : finrank K W = 2) (hres_dim : finrank K P = 2)
    (hcols : ∀ C : T, C.val.transpose ∈ matricesInto (S := Fin 3) F)
    (hvan : ∀ C : P, ∀ w ∈ W, C.val.val *ᵥ w = 0) :
    ∀ z ∉ W, ∀ f ∈ F, ∃ C ∈ T, C *ᵥ z = f := fun z hz => by
      let E : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
        { toFun := fun M => M *ᵥ z
          map_add' := fun _ _ => Matrix.add_mulVec _ _ _
          map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
      let A := P.map T.subtype
      have hdA : finrank K A = 2 := by
        unfold A
        rw [Submodule.finrank_map_subtype_eq,hres_dim]
      have him : A.map E ≤ F := by
        rintro _ ⟨_,⟨C,hC,rfl⟩,rfl⟩
        have hc := (mem_matricesInto F _).mp (hcols C)
        change C.val.transpose.vecMulLinear.range ≤ F at hc
        have hsum : C.val *ᵥ z = ∑ s : Fin 3, z s • C.val.transpose s := by
          ext p; simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
        change C.val *ᵥ z ∈ F
        rw [hsum]
        exact F.sum_mem fun s _ => F.smul_mem _ (hc (by
          rw [range_vecMulLinear]; exact Submodule.subset_span (Set.mem_range_self s)))
      have hker : A ⊓ E.ker = ⊥ := by
        apply le_antisymm _ bot_le
        rintro M ⟨⟨C,hC,rfl⟩,he⟩
        change C.val = 0
        ext p q
        have hCz : C.val *ᵥ z = 0 := he
        have hCW := hvan ⟨C,hC⟩
        have htop_wz : W ⊔ Submodule.span K {z} = ⊤ := by
          have hlt : W < W ⊔ Submodule.span K {z} := lt_of_le_of_ne le_sup_left
            (fun he => hz (by
              have hs : z ∈ W ⊔ Submodule.span K {z} := Submodule.mem_sup_right (Submodule.subset_span rfl)
              rwa [← he] at hs))
          have hdim := Submodule.finrank_lt_finrank_of_lt hlt
          exact Submodule.eq_top_of_finrank_eq (by
            have hle3 : finrank K ↥(W ⊔ Submodule.span K {z}) ≤ 3 := by
              have := Submodule.finrank_le (W ⊔ Submodule.span K {z})
              rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
            rw [hW2] at hdim; rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
        have hmem : Pi.single q (1 : K) ∈ W ⊔ Submodule.span K {z} := htop_wz ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hmem with ⟨w, hw, u, hu, hwu⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have h0 : C.val *ᵥ (Pi.single q (1 : K)) = 0 := by
          rw [← hwu, Matrix.mulVec_add, hCW w hw, Matrix.mulVec_smul, hCz, smul_zero, add_zero]
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 p
      have heq : A.map E = F := by
        have hd := (E.domRestrict A).finrank_range_add_finrank_ker
        rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
          ← Submodule.finrank_map_subtype_eq A,Submodule.map_comap_subtype,hker,
          finrank_bot,add_zero,hdA] at hd
        exact Submodule.eq_of_le_of_finrank_le him (hd.trans hF.symm).symm.le
      intro f hf
      have hfm : f ∈ A.map E := heq.symm ▸ hf
      obtain ⟨_,⟨C,_,rfl⟩,hC⟩ := hfm
      exact ⟨C.val,C.property,hC⟩

set_option maxHeartbeats 500000 in
lemma nine_plane_h3_dual_rank_one_aux_w63 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9) (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3)
    (B_vee : G → Matrix (Fin 3) (Fin 3) K) (hBvee_li : LinearIndependent K B_vee)
    (hdual : ∀ i j : G, trace (alg.V j.1 * B_vee i) = if j = i then 1 else 0)
    (hCB : ∀ C ∈ alg.toCoefficients.supportedTests G, ∀ i : G, C * B_vee i = trace (alg.W i.1 * C) • alg.U i.1)
    (hvis : ∀ i : G, (∃ C ∈ alg.toCoefficients.supportedTests G, trace (alg.W i.1 * C) ≠ 0) ∧ alg.U i.1 ≠ 0) :
    ∀ i : G, finrank K (B_vee i).mulVecLin.range = 1 := fun i => by
  let T := alg.toCoefficients.supportedTests G
  let φ : T →ₗ[K] Matrix (Fin 3) (Fin 3) K := {
    toFun := fun C => C.1 * B_vee i
    map_add' := fun _ _ => by simp [Matrix.add_mul]
    map_smul' := fun _ _ => by simp }
  obtain ⟨C₀, hC₀T, hC₀w⟩ := (hvis i).1
  have hUne := (hvis i).2
  have hφ_dim : finrank K φ.range = 1 := by
    apply le_antisymm
    · have hle : φ.range ≤ Submodule.span K {alg.U i.1} := by
        rintro _ ⟨C, rfl⟩; change C.1 * B_vee i ∈ Submodule.span K {alg.U i.1}
        rw [hCB C.1 C.2 i]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton hUne])
    · have hmem : alg.U i.1 ∈ φ.range := by
        refine ⟨(trace (alg.W i.1 * C₀))⁻¹ • ⟨C₀, hC₀T⟩, ?_⟩
        change ((trace (alg.W i.1 * C₀))⁻¹ • C₀) * B_vee i = alg.U i.1
        rw [Matrix.smul_mul, hCB C₀ hC₀T i, smul_smul, inv_mul_cancel₀ hC₀w, one_smul]
      have hpos : φ.range ≠ ⊥ := fun hb => hUne (by rwa [hb, Submodule.mem_bot] at hmem)
      by_contra! h0; have hz : finrank K φ.range = 0 := by omega
      exact hpos (Submodule.finrank_eq_zero.mp hz)
  let W := (B_vee i).mulVecLin.range
  have hW_pos : 1 ≤ finrank K W := by
    have hBne : B_vee i ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0)
      (by have h1 := hdual i i; rw [hz, Matrix.mul_zero, Matrix.trace_zero] at h1; simpa using h1.symm)
    have hne : W ≠ ⊥ := fun hb => hBne (Matrix.ext fun p q => by
      have hm : B_vee i *ᵥ Pi.single q (1 : K) ∈ W := ⟨Pi.single q 1, rfl⟩
      rw [hb, Submodule.mem_bot] at hm
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hm p)
    by_contra! h0; have hz : finrank K W = 0 := by omega
    exact hne (Submodule.finrank_eq_zero.mp hz)
  have hW_ne3 : finrank K W ≠ 3 := fun hW3 => by
    have hsurj : Function.Surjective (B_vee i).mulVecLin :=
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [hW3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))
    have hinjφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro C hCk; apply Subtype.ext
      have hCB0 : C.1 * B_vee i = 0 := LinearMap.mem_ker.mp hCk
      ext p q; obtain ⟨y, hy⟩ := hsurj (Pi.single q 1)
      change B_vee i *ᵥ y = Pi.single q 1 at hy
      have h0 := congrFun (congrArg (· *ᵥ y) hCB0) p
      rw [← Matrix.mulVec_mulVec, hy, Matrix.zero_mulVec] at h0
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
    have hd := φ.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr hinjφ, finrank_bot, add_zero, hφ_dim] at hd
    change 1 = finrank K (alg.toCoefficients.supportedTests G) at hd; omega
  have hW_ne2 : finrank K W ≠ 2 := fun hW2 => by
    let resW : T →ₗ[K] (W →ₗ[K] (Fin 3 → K)) := {
      toFun := fun C => { toFun := fun w => C.1 *ᵥ w.1, map_add' := fun _ _ => Matrix.mulVec_add _ _ _, map_smul' := fun r w => Matrix.mulVec_smul _ r w.1 }
      map_add' := fun _ _ => by ext w; simp [Matrix.add_mulVec]
      map_smul' := fun _ _ => by ext w; simp [Matrix.smul_mulVec] }
    have hker_eq : resW.ker = φ.ker := Submodule.ext fun C => by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]; constructor
      · intro hk; ext p q
        have hq := congrFun (DFunLike.congr_fun hk ⟨B_vee i *ᵥ Pi.single q 1, ⟨Pi.single q 1, rfl⟩⟩) p
        change (C.1 *ᵥ (B_vee i *ᵥ Pi.single q 1)) p = 0 at hq
        rw [Matrix.mulVec_mulVec] at hq
        simpa [φ, Matrix.mulVec, dotProduct, Pi.single_apply] using hq
      · intro hk; ext w p; obtain ⟨y, hy⟩ := w.2
        change B_vee i *ᵥ y = w.1 at hy
        change (C.1 *ᵥ w.1) p = 0
        rw [← hy, Matrix.mulVec_mulVec]
        have hk' : C.1 * B_vee i = 0 := hk
        rw [hk', Matrix.zero_mulVec]; rfl
    have hres_dim : finrank K resW.ker = 2 := by
      have hd := φ.finrank_range_add_finrank_ker; rw [hφ_dim] at hd
      change 1 + finrank K φ.ker = finrank K (alg.toCoefficients.supportedTests G) at hd
      rw [hker_eq]; omega
    have hres_surj : ∀ z ∉ W, ∀ f ∈ F, ∃ C ∈ T, C *ᵥ z = f :=
      eval_two_w63 T F W resW.ker hF hW2 hres_dim
        (fun C => alg.supportedTests_columns F G hG C) (fun C w hw => by
          have hkerC : resW C.1 = 0 := LinearMap.mem_ker.mp C.2
          exact DFunLike.congr_fun hkerC ⟨w,hw⟩)
    have h_all_in_W : ∀ i' : G, (B_vee i').transpose ∈ matricesInto (S := Fin 3) W := fun i' => by
      rw [mem_matricesInto]; rintro _ ⟨y, rfl⟩
      change y ᵥ* (B_vee i')ᵀ ∈ W; rw [Matrix.vecMul_transpose]
      by_contra hz
      have hF2 : F ≤ (Submodule.span K {alg.U i'.1 *ᵥ y}) := fun f hf => by
        obtain ⟨C, hCT, rfl⟩ := hres_surj (B_vee i' *ᵥ y) hz f hf
        rw [Matrix.mulVec_mulVec, hCB C hCT i', Matrix.smul_mulVec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hd := Submodule.finrank_mono hF2
      have hsp1 : finrank K (Submodule.span K ({alg.U i'.1 *ᵥ y} : Set (Fin 3 → K))) ≤ 1 := by
        have h1 : ({alg.U i'.1 *ᵥ y} : Set (Fin 3 → K)) = Set.range ![alg.U i'.1 *ᵥ y] := by ext v; simp
        rw [h1]; exact (finrank_range_le_card (R := K) ![alg.U i'.1 *ᵥ y]).trans (by simp)
      rw [hF] at hd; omega
    have hle6 := linearIndependent_subset_matricesInto_card_le_w63 B_vee hBvee_li Set.univ W (fun i _ => h_all_in_W i)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, hG9, hW2] at hle6; omega
  have hW_le3 : finrank K W ≤ 3 := by
    have := Submodule.finrank_le W; rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  change finrank K W = 1; omega

lemma nine_plane_h3_saturation_aux_w63 {I : Type*} [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9) (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3)
    (hH3 : finrank K (alg.toCoefficients.supportedTestImage G) = 3) :
    finrank K (Submodule.span K (alg.V '' G)) = 9 ∧
      LinearIndependent K (fun i : G => alg.V i.1) ∧
      ∃ B_vee : G → Matrix (Fin 3) (Fin 3) K,
        LinearIndependent K B_vee ∧
        (∀ i j : G, trace (alg.V j.1 * B_vee i) = if j = i then 1 else 0) ∧
        (∀ C ∈ alg.toCoefficients.supportedTests G, ∀ i : G,
          C * B_vee i = trace (alg.W i.1 * C) • alg.U i.1) ∧
        (∀ i : G, (∃ C ∈ alg.toCoefficients.supportedTests G, trace (alg.W i.1 * C) ≠ 0) ∧
          alg.U i.1 ≠ 0 ∧ finrank K (B_vee i).mulVecLin.range = 1) := by
  classical
  let T := alg.toCoefficients.supportedTests G
  let H := alg.toCoefficients.supportedTestImage G
  have hmass := alg.supportedTestImage_mass G
  rw [Fintype.card_fin, hH3] at hmass
  have hB_le9 : finrank K (Submodule.span K (alg.V '' G)) ≤ 9 := by
    have := Submodule.finrank_le (Submodule.span K (alg.V '' G))
    rwa [Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one] at this
  have hB9 : finrank K (Submodule.span K (alg.V '' G)) = 9 := by omega
  have hV_li : LinearIndependent K (fun i : G => alg.V i.1) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card G = finrank K (Submodule.span K (Set.range (fun i : G => alg.V i.1)))
    rw [← Set.image_eq_range, Set.fintypeCard_eq_ncard, hG9, hB9]
  have hB_top : Submodule.span K (Set.range (fun i : G => alg.V i.1)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← Set.image_eq_range, hB9, Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one])
  let bV : Basis G K (Matrix (Fin 3) (Fin 3) K) := Basis.mk hV_li (le_of_eq hB_top.symm)
  choose B_vee hB_vee using fun i : G => trace_repr_w62 (bV.coord i)
  have hdual : ∀ i j : G, trace (alg.V j.1 * B_vee i) = if j = i then 1 else 0 := fun i j => by
    have h1 := hB_vee i (alg.V j.1)
    rw [trace_mul_comm] at h1
    rw [← h1, show alg.V j.1 = bV j from (Basis.mk_apply hV_li _ j).symm, bV.coord_apply, bV.repr_self,
      Finsupp.single_apply] <;> simp [eq_comm]
  have hBvee_li : LinearIndependent K B_vee := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    have h0 := congrArg (fun M => trace (alg.V j.1 * M)) hc
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_zero, Matrix.trace_zero] at h0
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hCB : ∀ C ∈ T, ∀ i : G, C * B_vee i = trace (alg.W i.1 * C) • alg.U i.1 := fun C hC i => by
    apply Matrix.ext; intro p q
    have htr := alg.trace_identity (Matrix.single q p (1 : K)) (B_vee i) C
    have hsum : (∑ j : I, (trace (alg.U j * Matrix.single q p (1 : K)) * trace (alg.V j * B_vee i)) * trace (alg.W j * C)) =
        trace (alg.U i.1 * Matrix.single q p (1 : K)) * trace (alg.W i.1 * C) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ G)))]
      · rw [Finset.sum_eq_single i.1]
        · rw [hdual i i]; simp
        · intro j hjmem hj
          have hjG : j ∈ G := (Finset.mem_filter.mp hjmem).2
          have hne : (⟨j, hjG⟩ : G) ≠ i := fun h => hj (congrArg Subtype.val h)
          rw [hdual i ⟨j, hjG⟩]; simp [hne]
        · intro hm; exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
      · intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hW0 : trace (alg.W j * C) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC j hj
        rw [hW0, mul_zero]
    rw [hsum] at htr
    simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at htr
    simpa [mul_comm] using htr
  have hH_top : H = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [hH3, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hT_nonnull : ∀ z : Fin 3 → K, z ≠ 0 → ∃ C ∈ T, C *ᵥ z ≠ 0 := fun z hz => by
    by_contra! hall; apply hz
    have hmem : ∀ h ∈ H, h ⬝ᵥ z = 0 := fun h hh => by
      have hle : H ≤ coordinateHyperplane z := iSup_le (fun C => by
        rintro _ ⟨x, rfl⟩; change z ⬝ᵥ (x ᵥ* C.1) = 0
        rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, hall C.1 C.2, dotProduct_zero])
      rw [dotProduct_comm]; exact hle hh
    ext k; have h1 : Pi.single k (1 : K) ∈ H := hH_top ▸ Submodule.mem_top
    simpa [dotProduct, Pi.single_apply] using hmem (Pi.single k 1) h1
  have hvis : ∀ i : G, (∃ C ∈ T, trace (alg.W i.1 * C) ≠ 0) ∧ alg.U i.1 ≠ 0 := fun i => by
    have hBne : B_vee i ≠ 0 := fun hz => (one_ne_zero : (1 : K) ≠ 0)
      (by have h1 := hdual i i; rw [hz, Matrix.mul_zero, Matrix.trace_zero] at h1; simpa using h1.symm)
    obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, B_vee i *ᵥ y ≠ 0 := by
      by_contra! h0; apply hBne; ext p q; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h0 (Pi.single q 1)) p
    obtain ⟨C, hCT, _⟩ := hT_nonnull (B_vee i *ᵥ y) hy
    have hmul : (C * B_vee i) *ᵥ y ≠ 0 := by rwa [← Matrix.mulVec_mulVec]
    rw [hCB C hCT i, Matrix.smul_mulVec] at hmul
    exact ⟨⟨C, hCT, fun h0 => hmul (by rw [h0, zero_smul])⟩, fun h0 => hmul (by rw [h0, Matrix.zero_mulVec, smul_zero])⟩
  have hrk1 : ∀ i : G, finrank K (B_vee i).mulVecLin.range = 1 :=
    nine_plane_h3_dual_rank_one_aux_w63 alg F hF G hG hG9 hT3 B_vee hBvee_li hdual hCB hvis
  exact ⟨hB9, hV_li, B_vee, hBvee_li, hdual, hCB, fun i => ⟨(hvis i).1, (hvis i).2, hrk1 i⟩⟩

end DimNineAuxW63

end MMRank.ExactAlgorithm
