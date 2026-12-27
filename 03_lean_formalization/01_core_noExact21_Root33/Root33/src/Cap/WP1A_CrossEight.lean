import Cap.WP1A_CrossEightAux

set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section CrossEightW64

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private def A_in2 (A2 : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun r c => match r.1, c.1 with
    | 1, 1 => A2 0 0 | 1, 2 => A2 0 1 | 2, 1 => A2 1 0 | 2, 2 => A2 1 1 | _, _ => 0

private def B_in2 (B2 : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun r c => match r.1, c.1 with
    | 0, 1 => B2 0 0 | 0, 2 => B2 0 1 | 1, 1 => B2 1 0 | 1, 2 => B2 1 1 | _, _ => 0

private def C_in2 (C2 : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun r c => match r.1, c.1 with
    | 1, 0 => C2 0 0 | 1, 1 => C2 0 1 | 2, 0 => C2 1 0 | 2, 1 => C2 1 1 | _, _ => 0

private def a_mat2 (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => M i.succ j.succ

private def p_mat2 (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun j k => M j.succ k.castSucc

private def q_mat2 (M : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun k i => M k.castSucc i.succ

private lemma trace_C2B2A2_eq_w64 (C2 B2 A2 : Matrix (Fin 2) (Fin 2) K) :
    trace (C_in2 C2 * B_in2 B2 * A_in2 A2) = trace (C2 * B2 * A2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in2, B_in2, C_in2, Matrix.of_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma trace_U_A_in2_w64 (M : Matrix (Fin 3) (Fin 3) K) (A2 : Matrix (Fin 2) (Fin 2) K) :
    trace (M * A_in2 A2) = trace (a_mat2 M * A2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in2, a_mat2, Matrix.of_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring

private lemma trace_V_B_in2_w64 (M : Matrix (Fin 3) (Fin 3) K) (B2 : Matrix (Fin 2) (Fin 2) K) :
    trace (M * B_in2 B2) = trace (p_mat2 M * B2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, B_in2, p_mat2, Matrix.of_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one]; ring

private lemma trace_W_C_in2_w64 (M : Matrix (Fin 3) (Fin 3) K) (C2 : Matrix (Fin 2) (Fin 2) K) :
    trace (M * C_in2 C2) = trace (q_mat2 M * C2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, C_in2, q_mat2, Matrix.of_apply,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero, Fin.castSucc_one]; ring

private lemma trace_vecMulVec_mul_22_w64 (u v w z : Fin 2 → K) :
    trace (vecMulVec u v * vecMulVec w z) = (v ⬝ᵥ w) * (z ⬝ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two]; ring

private lemma isUnit_of_mulVec_injective_w64 {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α K) (hinj : Function.Injective M.mulVecLin) : IsUnit M := by
  let eM := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨⟨M, eM.symm.toLinearMap.toMatrix',
    by apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact LinearMap.ext eM.apply_symm_apply,
    by apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact LinearMap.ext eM.symm_apply_apply⟩, rfl⟩

private def evalMat3_w64 {J : Type*} [Fintype J]
    (M_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (J → K)) :
    (J → K) →ₗ[K] (Matrix (Fin 3) (Fin 3) K →ₗ[K] K) where
  toFun w :=
    { toFun := fun A => ∑ j : J, w j * M_map A j
      map_add' := fun _ _ => by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [map_smul, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  map_add' _ _ := LinearMap.ext fun _ => by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := LinearMap.ext fun _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma evalMat3_ker_dim_w64 {J : Type*} [Fintype J]
    (M_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (J → K)) (hM_inj : Function.Injective M_map) :
    finrank K (evalMat3_w64 M_map).ker = Fintype.card J - 9 := by
  have hev_surj : Function.Surjective (evalMat3_w64 M_map) := fun φ => by
    let eM := LinearEquiv.ofInjective M_map hM_inj
    obtain ⟨W_c, hcpl⟩ := Submodule.exists_isCompl M_map.range
    let ψ : (J → K) →ₗ[K] K := (φ.comp eM.symm.toLinearMap).comp (M_map.range.projectionOnto W_c hcpl)
    refine ⟨fun j => ψ (Pi.single j 1), LinearMap.ext fun A => ?_⟩
    have hsum : M_map A = ∑ j : J, M_map A j • Pi.single j (1 : K) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j (fun x _ hxj => by simp [hxj.symm]) (fun hm => False.elim (hm (Finset.mem_univ j))), if_pos rfl, mul_one]
    have hv_rng : M_map A ∈ M_map.range := LinearMap.mem_range.mpr ⟨A, rfl⟩
    have hpr := Submodule.projectionOnto_apply_left hcpl ⟨M_map A, hv_rng⟩
    calc ∑ j : J, ψ (Pi.single j 1) * M_map A j = ∑ j : J, M_map A j * ψ (Pi.single j 1) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ψ (M_map A) := by conv_rhs => rw [hsum, map_sum]; exact (Finset.sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul]).symm
      _ = φ (eM.symm ((M_map.range.projectionOnto W_c hcpl) (⟨M_map A, hv_rng⟩ : M_map.range))) := rfl
      _ = φ (eM.symm (eM A)) := by rw [hpr]; rfl
      _ = φ A := congrArg φ (eM.symm_apply_apply A)
  have hd := (evalMat3_w64 M_map).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one, Module.finrank_fintype_fun_eq_card] at hd
  omega

private lemma cross_eight_j_col2_nonzero_w64
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm8 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard = 8)
    (hV_I : ∀ i ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}, ∀ r : Fin 3, alg.V i r 2 = 0)
    (hV_J : ∀ j ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ, ∀ c : Fin 2, alg.V j 0 c.castSucc = 0) :
    ∀ j ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ, ∃ r : Fin 3, alg.V j r 2 ≠ 0 := by
  classical
  let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}; let J : Set I := I_setᶜ
  let e_col : I → (Fin 3 → K) := fun i r => alg.V i r 2
  let J_e := {j : J // e_col j.1 ≠ 0}; let J_off := {j : J // e_col j.1 = 0}
  have hJ13 : Fintype.card J = 13 := by
    have hs := I_set.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, hl, hm8] at hs
    change 8 + J.ncard = 21 at hs; rw [← Set.fintypeCard_eq_ncard J] at hs; omega
  have hcard_Je_off : Fintype.card J_e + Fintype.card J_off = 13 := by
    have hcs := Fintype.card_subtype_compl (fun j : J => e_col j.1 = 0)
    have hle : Fintype.card J_off ≤ 13 := by rw [← hJ13]; exact Fintype.card_subtype_le _
    rw [hJ13] at hcs; change Fintype.card J_e = 13 - Fintype.card J_off at hcs; omega
  -- Rank 9 A_map on J_e
  let A_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (J_e → K) :=
    { toFun := fun A j => trace (alg.U j.1.1 * A)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  have hA_inj : Function.Injective A_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro A hA
    ext r c
    have hlhs : trace (vecMulVec (Pi.single c (1 : K)) (Pi.single (2 : Fin 3) (1 : K)) *
        vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K)) * A) = A r c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply]
      rw [Finset.sum_eq_single c (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi]) (fun hm => False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single r (fun j _ hj => by simp [hj]) (fun hm => False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single 2 (fun k _ hk => by simp [hk]) (fun hm => False.elim (hm (Finset.mem_univ _)))]; simp
    have h0 := alg.trace_identity A (vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K)))
      (vecMulVec (Pi.single c (1 : K)) (Pi.single (2 : Fin 3) (1 : K)))
    rw [hlhs] at h0; rw [h0]; apply Finset.sum_eq_zero; intro i _
    by_cases hiI : i ∈ I_set
    · have hV0 : trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K))) = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
        simp [hV_I i hiI]
      rw [hV0, mul_zero, zero_mul]
    · by_cases hi_e : e_col i ≠ 0
      · have hA0 := congrFun (LinearMap.mem_ker.mp hA) ⟨⟨i, hiI⟩, hi_e⟩
        change trace (alg.U i * A) = 0 at hA0; rw [hA0, zero_mul, zero_mul]
      · push Not at hi_e
        have hV0 : trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K))) = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
          have h0e : ∀ q : Fin 3, alg.V i q 2 = 0 := fun q => congrFun hi_e q
          simp [h0e]
        rw [hV0, mul_zero, zero_mul]
  have hn_ge9 : 9 ≤ Fintype.card J_e := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hA_inj
    rwa [Module.finrank_matrix, finrank_self, Fintype.card_fin, mul_one, Module.finrank_fintype_fun_eq_card] at h1
  -- evalA kernel dimension = n - 9
  let evalA := evalMat3_w64 A_map
  have hevA_ker_dim : finrank K evalA.ker = Fintype.card J_e - 9 := evalMat3_ker_dim_w64 A_map hA_inj
  have hq_in_ker : ∀ (b : Fin 3 → K) (C2 : Matrix (Fin 2) (Fin 2) K),
      (fun j : J_e => (e_col j.1.1 ⬝ᵥ b) * trace (q_mat2 (alg.W j.1.1) * C2)) ∈ evalA.ker := fun b C2 => by
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro A
    have h0 := alg.trace_identity A (vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b) (C_in2 C2)
    have hlhs : trace (C_in2 C2 * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b * A) = 0 := by
      have hCB : C_in2 C2 * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b = 0 := by
        ext r s; simp [Matrix.mul_apply, C_in2, vecMulVec, Pi.single_apply, Fin.sum_univ_three]
      rw [hCB, Matrix.zero_mul, Matrix.trace_zero]
    rw [hlhs] at h0
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ I_setᶜ ∧ e_col i ≠ 0)),
        trace (alg.U i * A) * trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b) *
          trace (alg.W i * C_in2 C2)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2; rw [not_and_or, not_not] at hnot
        have hV0 : trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b) = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
          rcases hnot with hiI | hi0
          · simp [hV_I i (not_not.mp hiI)]
          · have h0e : ∀ q : Fin 3, alg.V i q 2 = 0 := fun q => congrFun hi0 q
            simp [h0e]
        rw [hV0, mul_zero, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_setᶜ ∧ e_col i ≠ 0), h_not, add_zero] at h0
    change (∑ j : J_e, ((e_col j.1.1 ⬝ᵥ b) * trace (q_mat2 (alg.W j.1.1) * C2)) * trace (alg.U j.1.1 * A)) = 0
    refine (Finset.sum_bij (fun j _ => j.1.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun x hx => ⟨⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩, (Finset.mem_filter.mp hx).2.2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => by
        have hV : trace (alg.V j.1.1 * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b) = e_col j.1.1 ⬝ᵥ b := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply,
            Fin.sum_univ_three, e_col, dotProduct]
          simp
        rw [hV, trace_W_C_in2_w64]; ring).trans h0.symm
  -- Bounding dim Q_sub ≤ n - 9
  let Q_sub := Submodule.span K (Set.range (fun j : J_e => q_mat2 (alg.W j.1.1)))
  let q_dim := finrank K Q_sub
  have hQ_le : q_dim ≤ Fintype.card J_e - 9 := by
    obtain ⟨S, hScard, hSli⟩ := pick_span_basis_subset_w64 (fun j : J_e => q_mat2 (alg.W j.1.1)) q_dim le_rfl
    let V_S := Submodule.span K (Set.range (fun k : S => q_mat2 (alg.W k.1.1.1)))
    let bS : Basis S K V_S := Basis.span hSli
    obtain ⟨W_S, hcpl_S⟩ := Submodule.exists_isCompl V_S
    let proj_S := V_S.projectionOnto W_S hcpl_S
    choose C_dual hC_dual using fun k : S => trace_repr_w62 ((bS.coord k).comp proj_S)
    have hC_delta : ∀ q p : S, trace (q_mat2 (alg.W q.1.1.1) * C_dual p) = if q = p then 1 else 0 := fun q p => by
      rw [← trace_mul_comm, ← hC_dual p]
      have hmem : q_mat2 (alg.W q.1.1.1) ∈ V_S := Submodule.subset_span ⟨q, rfl⟩
      have hpj := V_S.projectionOnto_apply_left hcpl_S ⟨q_mat2 (alg.W q.1.1.1), hmem⟩
      change bS.coord p (proj_S (q_mat2 (alg.W q.1.1.1))) = _
      rw [hpj, ← Basis.span_apply hSli q, bS.coord_apply, bS.repr_self, Finsupp.single_apply] <;> simp [eq_comm]
    choose b_dual hb_dual using fun k : S => exists_dotProduct_eq_one (e_col k.1.1.1) k.1.2
    let f_vec : S → evalA.ker := fun k => ⟨_, hq_in_ker (b_dual k) (C_dual k)⟩
    have hli_f : LinearIndependent K f_vec := by
      rw [Fintype.linearIndependent_iff]; intro a ha k
      have hk := congrArg (fun z : evalA.ker => z.1 k.1) ha
      simp only [Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        ZeroMemClass.coe_zero, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · dsimp only [f_vec] at hk
        rw [dotProduct_comm (e_col k.1.1.1), hb_dual k, hC_delta k k, if_pos rfl, one_mul, mul_one] at hk
        exact hk
      · intro k' _ hk'
        dsimp only [f_vec]; rw [hC_delta k k', if_neg hk'.symm, mul_zero, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ k))
    have hle := (Submodule.finrank_le (Submodule.span K (Set.range f_vec))).trans'
      (by rw [finrank_span_eq_card hli_f, Fintype.card_coe, hScard])
    omega
  -- Quotient test space T_22 ≤ Mat_2(K)
  let T_22 : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
    { carrier := {C2 | ∀ q ∈ Q_sub, trace (q * C2) = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun h1 h2 q hq => by rw [Matrix.mul_add, trace_add, h1 q hq, h2 q hq, add_zero]
      smul_mem' := fun r _ h q hq => by rw [Matrix.mul_smul, trace_smul, h q hq, smul_zero] }
  have hT22_dim : 4 - (Fintype.card J_e - 9) ≤ finrank K T_22 := by
    let ann : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Q_sub →ₗ[K] K) :=
      { toFun := fun C2 =>
          { toFun := fun q => trace (q.1 * C2)
            map_add' := fun _ _ => by simp [Matrix.add_mul, trace_add]
            map_smul' := fun _ _ => by simp [Matrix.smul_mul, trace_smul] }
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_add, trace_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_smul, trace_smul] }
    have hann_ker : ann.ker = T_22 := by
      ext C2; simp only [LinearMap.mem_ker, T_22, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_setOf_eq, LinearMap.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.zero_apply, Subtype.forall]
      rfl
    have hd := ann.finrank_range_add_finrank_ker
    have hrle : finrank K ann.range ≤ q_dim :=
      (Submodule.finrank_le ann.range).trans (by rw [Subspace.dual_finrank_eq])
    rw [hann_ker, Module.finrank_matrix, finrank_self, Fintype.card_fin] at hd
    omega
  -- Exact ⟨2, 2, 2⟩ identity on J_off for all C2 ∈ T_22
  have hker222 : ∀ (A2 B2 : Matrix (Fin 2) (Fin 2) K) (C2 : Matrix (Fin 2) (Fin 2) K),
      C2 ∈ T_22 → trace (C2 * B2 * A2) =
        ∑ j : J_off, trace (a_mat2 (alg.U j.1.1) * A2) * trace (p_mat2 (alg.V j.1.1) * B2) *
          trace (q_mat2 (alg.W j.1.1) * C2) := fun A2 B2 C2 hC2 => by
    have h0 := alg.trace_identity (A_in2 A2) (B_in2 B2) (C_in2 C2)
    rw [trace_C2B2A2_eq_w64] at h0; rw [h0]
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ (i ∈ I_setᶜ ∧ e_col i = 0)),
        trace (alg.U i * A_in2 A2) * trace (alg.V i * B_in2 B2) * trace (alg.W i * C_in2 C2)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2; rw [not_and_or] at hnot
        by_cases hiI : i ∈ I_set
        · have hU0 : trace (alg.U i * A_in2 A2) = 0 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in2, Matrix.of_apply, Fin.sum_univ_three]
            simp [hiI 1 1 (by decide) (by decide), hiI 1 2 (by decide) (by decide),
              hiI 2 1 (by decide) (by decide), hiI 2 2 (by decide) (by decide)]
          rw [hU0, zero_mul, zero_mul]
        · have hi_nz : e_col i ≠ 0 := hnot.resolve_left (fun h => hiI (not_not.mp h))
          have hW0 : trace (alg.W i * C_in2 C2) = 0 := by
            rw [trace_W_C_in2_w64]
            exact hC2 _ (Submodule.subset_span ⟨⟨⟨i, hiI⟩, hi_nz⟩, rfl⟩)
          rw [hW0, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ I_setᶜ ∧ e_col i = 0), h_not, add_zero]
    exact (Finset.sum_bij (fun j _ => j.1.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.1.2, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      (fun x hx => ⟨⟨⟨x, (Finset.mem_filter.mp hx).2.1⟩, (Finset.mem_filter.mp hx).2.2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => by rw [trace_U_A_in2_w64, trace_V_B_in2_w64, trace_W_C_in2_w64]).symm
  -- Rule out n ∈ {9, 10, 11, 12}
  by_contra! hex_off
  obtain ⟨j₀, hj₀J, hj₀_off⟩ := hex_off
  have hJoff_pos : 0 < Fintype.card J_off :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨j₀, hj₀J⟩, funext hj₀_off⟩⟩
  have hn_lt13 : Fintype.card J_e ≤ 12 := by omega
  let A_flat : Matrix (Fin 2) (Fin 2) K →ₗ[K] (J_off → K) :=
    { toFun := fun A2 j => trace (a_mat2 (alg.U j.1.1) * A2)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  let P_flat : Matrix (Fin 2) (Fin 2) K →ₗ[K] (J_off → K) :=
    { toFun := fun B2 j => trace (p_mat2 (alg.V j.1.1) * B2)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  -- Helper: annihilator of T_22 has dim = 4 - finrank T_22
  let annT : Matrix (Fin 2) (Fin 2) K →ₗ[K] (T_22 →ₗ[K] K) :=
    { toFun := fun M =>
        { toFun := fun C2 => trace (C2.1 * M)
          map_add' := fun _ _ => by simp [Matrix.add_mul, trace_add]
          map_smul' := fun _ _ => by simp [Matrix.smul_mul, trace_smul] }
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  have hannT_surj : Function.Surjective annT := fun φ => by
    obtain ⟨W_t, hcpl_t⟩ := Submodule.exists_isCompl T_22
    obtain ⟨M, hM⟩ := trace_repr_w62 (φ.comp (T_22.projectionOnto W_t hcpl_t))
    refine ⟨M, LinearMap.ext fun C2 => ?_⟩
    change trace (C2.1 * M) = φ C2
    rw [trace_mul_comm, ← hM C2.1, LinearMap.comp_apply, T_22.projectionOnto_apply_left hcpl_t C2]
  have hannT_ker_dim : finrank K annT.ker ≤ 4 - finrank K T_22 := by
    have hd := annT.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hannT_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_matrix, finrank_self, Fintype.card_fin] at hd
    omega
  -- Case split on n = 9, 10, 11, 12
  have hn_cases : Fintype.card J_e = 9 ∨ Fintype.card J_e = 10 ∨ Fintype.card J_e = 11 ∨ Fintype.card J_e = 12 := by omega
  rcases hn_cases with hn9 | hn10 | hn11 | hn12
  · -- h = 0: |J_off| = 4, T_22 = ⊤, simultaneous diagonalization via cross_capacity_simultaneous_diag_impossible
    have hT_top : T_22 = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hle : finrank K T_22 ≤ 4 := (Submodule.finrank_le T_22).trans (by rw [Module.finrank_matrix, finrank_self, Fintype.card_fin])
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin]; omega)
    have hA_inj2 : Function.Injective A_flat := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro A2 hA2
      have h_all : ∀ C2 : Matrix (Fin 2) (Fin 2) K, trace (C2 * 1 * A2) = 0 := fun C2 => by
        rw [hker222 A2 1 C2 (hT_top ▸ Submodule.mem_top)]
        exact Finset.sum_eq_zero fun j _ => by
          have hj0 : trace (a_mat2 (alg.U j.1.1) * A2) = 0 := congrFun (LinearMap.mem_ker.mp hA2) j
          rw [hj0, zero_mul, zero_mul]
      ext r c; have h1 := h_all (Matrix.single c r 1)
      fin_cases r <;> fin_cases c <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, Fin.ext_iff] at h1 ⊢ <;> exact h1
    have hP_inj2 : Function.Injective P_flat := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro B2 hB2
      have h_all : ∀ C2 : Matrix (Fin 2) (Fin 2) K, trace (C2 * B2 * 1) = 0 := fun C2 => by
        rw [hker222 1 B2 C2 (hT_top ▸ Submodule.mem_top)]
        exact Finset.sum_eq_zero fun j _ => by
          have hj0 : trace (p_mat2 (alg.V j.1.1) * B2) = 0 := congrFun (LinearMap.mem_ker.mp hB2) j
          rw [hj0, mul_zero, zero_mul]
      ext r c; have h1 := h_all (Matrix.single c r 1)
      fin_cases r <;> fin_cases c <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, Fin.ext_iff] at h1 ⊢ <;> exact h1
    have hcard4 : Fintype.card J_off = 4 := by omega
    let eOff : Fin 2 × Fin 2 ≃ J_off := finProdFinEquiv.trans (Fintype.equivFinOfCardEq hcard4).symm
    let eJ : (J_off → K) ≃ₗ[K] (Fin 2 × Fin 2 → K) := LinearEquiv.funCongrLeft K K eOff
    let eA2 : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] (Fin 2 × Fin 2 → K) :=
      LinearEquiv.ofBijective (eJ.toLinearMap.comp A_flat) ⟨eJ.injective.comp hA_inj2,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [Module.finrank_matrix, finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin])).mp
          (eJ.injective.comp hA_inj2)⟩
    let eP2 : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] (Fin 2 × Fin 2 → K) :=
      LinearEquiv.ofBijective (eJ.toLinearMap.comp P_flat) ⟨eJ.injective.comp hP_inj2,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [Module.finrank_matrix, finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin])).mp
          (eJ.injective.comp hP_inj2)⟩
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := Matrix.of fun x ac => (eA2.symm (Pi.single x 1)) ac.2 ac.1
    let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := Matrix.of fun bc y => (eP2.symm (Pi.single y 1)) bc.1 bc.2
    have hU_unit : IsUnit U := by
      have hinj : Function.Injective U.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
        -- Uᵀ *ᵥ w = 0 ⇒ ∑ x, w x • A2_x = 0
        have hli : LinearIndependent K (fun x : Fin 2 × Fin 2 => eA2.symm (Pi.single x 1)) := by
          rw [Fintype.linearIndependent_iff]; intro f hf x
          have h1 := congrFun (congrArg eA2 hf) x
          rw [map_sum] at h1; simp only [map_smul, LinearEquiv.apply_symm_apply, map_zero, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Pi.zero_apply] at h1
          exact h1
        have hU_T : IsUnit U.transpose := by
          have hinjT : Function.Injective U.transpose.mulVecLin := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
            have hsum : (∑ x : Fin 2 × Fin 2, w x • eA2.symm (Pi.single x 1)) = 0 := by
              ext c a
              have hca := congrFun (LinearMap.mem_ker.mp hw) (a, c)
              simpa [U, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
                Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hca
            ext x; exact Fintype.linearIndependent_iff.mp hli w hsum x
          exact isUnit_of_mulVec_injective_w64 U.transpose hinjT
        obtain ⟨uT, huT⟩ := hU_T
        let u : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)ˣ :=
          ⟨uT.val.transpose, uT.inv.transpose,
            by rw [← Matrix.transpose_mul, uT.inv_val, Matrix.transpose_one],
            by rw [← Matrix.transpose_mul, uT.val_inv, Matrix.transpose_one]⟩
        have hvu : u.val *ᵥ v = 0 := by
          have : u.val = U := by rw [← Matrix.transpose_transpose U]; exact congrArg Matrix.transpose huT
          rw [this]; exact LinearMap.mem_ker.mp hv
        have := congrArg (u.inv *ᵥ ·) hvu; rwa [Matrix.mulVec_mulVec, u.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact isUnit_of_mulVec_injective_w64 U hinj
    have hV_unit : IsUnit V := by
      have hli : LinearIndependent K (fun y : Fin 2 × Fin 2 => eP2.symm (Pi.single y 1)) := by
        rw [Fintype.linearIndependent_iff]; intro f hf y
        have h1 := congrFun (congrArg eP2 hf) y
        rw [map_sum] at h1; simp only [map_smul, LinearEquiv.apply_symm_apply, map_zero, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Pi.zero_apply] at h1
        exact h1
      have hinj : Function.Injective V.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
        have hsum : (∑ y : Fin 2 × Fin 2, w y • eP2.symm (Pi.single y 1)) = 0 := by
          ext b c
          have hbc := congrFun (LinearMap.mem_ker.mp hw) (b, c)
          simpa [V, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hbc
        ext y; exact Fintype.linearIndependent_iff.mp hli w hsum y
      exact isUnit_of_mulVec_injective_w64 V hinj
    have hdiag : ∀ M : Matrix (Fin 2) (Fin 2) K, ∀ x y : Fin 2 × Fin 2, x ≠ y →
        (U * crossBlockMat M * V) x y = 0 := fun M x y hxy => by
      have h_mul : (U * crossBlockMat M * V) x y =
          trace (M * (eP2.symm (Pi.single y 1)) * (eA2.symm (Pi.single x 1))) := by
        simp [Matrix.mul_apply, U, V, crossBlockMat, Matrix.trace, Matrix.diag_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff]
        ring
      rw [h_mul, hker222 _ _ M (hT_top ▸ Submodule.mem_top)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hA_j := congrFun (eA2.apply_symm_apply (Pi.single x 1)) (eOff.symm j)
      have hP_j := congrFun (eP2.apply_symm_apply (Pi.single y 1)) (eOff.symm j)
      have heA2 : ∀ M k, eA2 M k = trace (a_mat2 (alg.U (eOff k).1.1) * M) := fun _ _ => rfl
      have heP2 : ∀ M k, eP2 M k = trace (p_mat2 (alg.V (eOff k).1.1) * M) := fun _ _ => rfl
      rw [heA2, Equiv.apply_symm_apply] at hA_j; rw [heP2, Equiv.apply_symm_apply] at hP_j
      rw [hA_j, hP_j]
      by_cases hjx : eOff.symm j = x <;> simp [hjx, hxy, Ne.symm hxy]
    exact cross_capacity_simultaneous_diag_impossible U V hU_unit hV_unit hdiag
  · -- h = 1: |J_off| = 3, finrank T_22 ≥ 3 ⇒ dim annT.ker ≤ 1, but ker P_flat ≠ ⊥ gives 2-D in annT.ker
    have hcard3 : Fintype.card J_off = 3 := by omega
    have hker_ne : P_flat.ker ≠ ⊥ := fun hk => by
      have h4 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hcard3] at h4; omega
    obtain ⟨B2, hB2_ker, hB2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, B2 a b ≠ 0 := by by_contra! h0; exact hB2_ne (Matrix.ext fun i j => h0 i j)
    let M₀ := B2 * Matrix.single b (0 : Fin 2) (1 : K)
    let M₁ := B2 * Matrix.single b (1 : Fin 2) (1 : K)
    have hM_in : ∀ c : Fin 2, B2 * Matrix.single b c (1 : K) ∈ annT.ker := fun c => by
      rw [LinearMap.mem_ker]; apply LinearMap.ext; intro C2
      change trace (C2.1 * (B2 * Matrix.single b c 1)) = 0
      rw [← Matrix.mul_assoc, hker222 (Matrix.single b c 1) B2 C2 C2.2]
      exact Finset.sum_eq_zero fun j _ => by
        have hj0 : trace (p_mat2 (alg.V j.1.1) * B2) = 0 := congrFun (LinearMap.mem_ker.mp hB2_ker) j
        rw [hj0, mul_zero, zero_mul]
    have hli : LinearIndependent K ![M₀, M₁] := by
      rw [LinearIndependent.pair_iff]; intro s t hst
      have hs0 := congrFun (congrFun hst a) 0; have ht1 := congrFun (congrFun hst a) 1
      simp only [M₀, M₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.single_apply,
        Fin.sum_univ_two, Matrix.zero_apply] at hs0 ht1
      fin_cases b
      · have hba : B2 a 0 ≠ 0 := by simpa using hab
        simp [Fin.mk.injEq, hba] at hs0 ht1; exact ⟨hs0, ht1⟩
      · have hba : B2 a 1 ≠ 0 := by simpa using hab
        simp [Fin.mk.injEq, hba] at hs0 ht1; exact ⟨hs0, ht1⟩
    have h2 := (Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; fin_cases k <;> [exact hM_in 0; exact hM_in 1]) : Submodule.span K (Set.range ![M₀, M₁]) ≤ annT.ker)).trans'
      (by rw [finrank_span_eq_card hli, Fintype.card_fin])
    omega
  · -- h = 2: |J_off| = 2, finrank T_22 ≥ 2 ⇒ dim annT.ker ≤ 2, A_flat.ker and P_flat.ker force incompatible lines
    have hcard2 : Fintype.card J_off = 2 := by omega
    have hA_ker_ge2 : 2 ≤ finrank K A_flat.ker := by
      have hd := A_flat.finrank_range_add_finrank_ker
      have hr : finrank K A_flat.range ≤ 2 :=
        (Submodule.finrank_le A_flat.range).trans (by rw [Module.finrank_fintype_fun_eq_card, hcard2])
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin] at hd; omega
    have hP_ker_ne : P_flat.ker ≠ ⊥ := fun hk => by
      have h4 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
      rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, hcard2] at h4; omega
    have hA_mul_in : ∀ A2 ∈ A_flat.ker, ∀ B2 : Matrix (Fin 2) (Fin 2) K, B2 * A2 ∈ annT.ker := fun A2 hA2 B2 => by
      rw [LinearMap.mem_ker]; apply LinearMap.ext; intro C2
      change trace (C2.1 * (B2 * A2)) = 0
      rw [← Matrix.mul_assoc, hker222 A2 B2 C2 C2.2]
      exact Finset.sum_eq_zero fun j _ => by
        have hj0 : trace (a_mat2 (alg.U j.1.1) * A2) = 0 := congrFun (LinearMap.mem_ker.mp hA2) j
        rw [hj0, zero_mul, zero_mul]
    have hB_mul_in : ∀ B2 ∈ P_flat.ker, ∀ A2 : Matrix (Fin 2) (Fin 2) K, B2 * A2 ∈ annT.ker := fun B2 hB2 A2 => by
      rw [LinearMap.mem_ker]; apply LinearMap.ext; intro C2
      change trace (C2.1 * (B2 * A2)) = 0
      rw [← Matrix.mul_assoc, hker222 A2 B2 C2 C2.2]
      exact Finset.sum_eq_zero fun j _ => by
        have hj0 : trace (p_mat2 (alg.V j.1.1) * B2) = 0 := congrFun (LinearMap.mem_ker.mp hB2) j
        rw [hj0, mul_zero, zero_mul]
    have hA_rk1 : ∀ A2 ∈ A_flat.ker, A2 ≠ 0 → ∃ u v : Fin 2 → K, u ≠ 0 ∧ v ≠ 0 ∧ A2 = vecMulVec u v := by
      intro A2 hA2 hAne
      by_cases hdet : IsUnit A2.det
      · have hunit := (Matrix.isUnit_iff_isUnit_det A2).mpr hdet; obtain ⟨uA, huA⟩ := hunit
        have htop : (⊤ : Submodule K (Matrix (Fin 2) (Fin 2) K)) ≤ annT.ker := fun M _ => by
          rw [show M = (M * uA.inv) * A2 from by rw [Matrix.mul_assoc, ← huA, uA.inv_val, Matrix.mul_one]]
          exact hA_mul_in A2 hA2 _
        have h4 := Submodule.finrank_mono htop; rw [finrank_top, Module.finrank_matrix, finrank_self, Fintype.card_fin] at h4
        omega
      · have h0 : A2 0 0 * A2 1 1 = A2 0 1 * A2 1 0 := by
          have hd : A2.det = 0 := Classical.by_contradiction fun hnz => hdet (Ne.isUnit hnz)
          rw [Matrix.det_fin_two] at hd; exact sub_eq_zero.mp hd
        by_cases hr0 : (A2 0 : Fin 2 → K) = 0
        · have hr1 : (A2 1 : Fin 2 → K) ≠ 0 := fun h1 => hAne (Matrix.ext fun i j => by fin_cases i <;> simp [congrFun hr0 j, congrFun h1 j])
          exact ⟨Pi.single 1 1, A2 1, fun h => one_ne_zero (congrFun h 1), hr1, Matrix.ext fun i j => by
            fin_cases i <;> simp [vecMulVec, Pi.single_apply, congrFun hr0 j]⟩
        · have hex : ∃ c : K, A2 1 = c • A2 0 := by
            obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hr0
            refine ⟨A2 1 j₀ * (A2 0 j₀)⁻¹, funext fun j => ?_⟩
            fin_cases j₀ <;> fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul]
            · rw [mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
            · calc A2 1 1 = (A2 0 0)⁻¹ * (A2 0 0 * A2 1 1) := by rw [← mul_assoc, inv_mul_cancel₀ (by simpa using hj₀), one_mul]
                _ = (A2 0 0)⁻¹ * (A2 0 1 * A2 1 0) := by rw [h0]
                _ = A2 1 0 * (A2 0 0)⁻¹ * A2 0 1 := by ring
            · calc A2 1 0 = (A2 0 1)⁻¹ * (A2 0 1 * A2 1 0) := by rw [← mul_assoc, inv_mul_cancel₀ (by simpa using hj₀), one_mul]
                _ = (A2 0 1)⁻¹ * (A2 0 0 * A2 1 1) := by rw [← h0]
                _ = A2 1 1 * (A2 0 1)⁻¹ * A2 0 0 := by ring
            · rw [mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
          obtain ⟨c, hc⟩ := hex
          exact ⟨![1, c], A2 0, fun h => one_ne_zero (congrFun h 0), hr0, Matrix.ext fun i j => by
            fin_cases i <;> simp [vecMulVec, hc]⟩
    obtain ⟨A₂, hA2_mem, hA2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show A_flat.ker ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hA_ker_ge2; omega)
    obtain ⟨u_A, v_A, huA, hvA, hA2_eq⟩ := hA_rk1 A₂ hA2_mem hA2_ne
    have hann_eq_row : annT.ker = Submodule.span K (Set.range (fun w : Fin 2 → K => vecMulVec w v_A)) := by
      let S_row := Submodule.span K (Set.range (fun w : Fin 2 → K => vecMulVec w v_A))
      have hS_le : S_row ≤ annT.ker := Submodule.span_le.mpr (by
        rintro _ ⟨w, rfl⟩
        obtain ⟨u₀, hu₀⟩ := exists_dotProduct_eq_one u_A huA
        have hmul : vecMulVec w u₀ * A₂ = vecMulVec w v_A := by
          rw [hA2_eq]; ext r c; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply]
          calc ∑ x : Fin 2, (w r * u₀ x) * (u_A x * v_A c) = w r * (u₀ ⬝ᵥ u_A) * v_A c := by
                simp only [dotProduct, Fin.sum_univ_two]; ring
            _ = w r * v_A c := by rw [hu₀, mul_one]
        dsimp only; rw [← hmul]; exact hA_mul_in A₂ hA2_mem _)
      have hS_dim : finrank K S_row = 2 := by
        let emb : (Fin 2 → K) →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
          { toFun := fun w => vecMulVec w v_A, map_add' := fun _ _ => by ext r c; simp [vecMulVec, add_mul],
            map_smul' := fun _ _ => by ext r c; simp [vecMulVec]; ring }
        have hinj : Function.Injective emb := fun w₁ w₂ h => by
          obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hvA; ext r
          exact mul_right_cancel₀ hc₀ (congrFun (congrFun h r) c₀)
        have hrng : emb.range = S_row := by
          apply le_antisymm; · rintro _ ⟨w, rfl⟩; exact Submodule.subset_span ⟨w, rfl⟩
          · exact Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact ⟨w, rfl⟩)
        rw [← hrng, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hle_ker := Submodule.finrank_mono hS_le
      exact (Submodule.eq_of_le_of_finrank_eq hS_le (by omega)).symm
    obtain ⟨B₂, hB2_mem, hB2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ker_ne
    obtain ⟨a₀, b₀, hab₀⟩ : ∃ a₀ b₀ : Fin 2, B₂ a₀ b₀ ≠ 0 := by by_contra! h0; exact hB2_ne (Matrix.ext fun r c => h0 r c)
    let w_B : Fin 2 → K := fun r => B₂ r b₀
    have hwB_ne : w_B ≠ 0 := fun h => hab₀ (congrFun h a₀)
    have hcol_in : ∀ z : Fin 2 → K, vecMulVec w_B z ∈ annT.ker := fun z => by
      have hmul : B₂ * vecMulVec (Pi.single b₀ (1 : K)) z = vecMulVec w_B z := by
        ext r c; simp [Matrix.mul_apply, vecMulVec, Pi.single_apply, w_B]
      rw [← hmul]; exact hB_mul_in B₂ hB2_mem _
    have h_span_form : ∀ M ∈ Submodule.span K (Set.range (fun w : Fin 2 → K => vecMulVec w v_A)),
        ∃ w : Fin 2 → K, M = vecMulVec w v_A := fun M hm => by
      induction hm using Submodule.span_induction with
      | mem _ h => exact let ⟨w, hw⟩ := h; ⟨w, hw.symm⟩
      | zero => exact ⟨0, by ext r c; simp [vecMulVec]⟩
      | add _ _ _ _ ih1 ih2 => obtain ⟨x₁, hx1⟩ := ih1; obtain ⟨x₂, hx2⟩ := ih2; exact ⟨x₁ + x₂, by rw [hx1, hx2]; ext r c; simp [vecMulVec, add_mul]⟩
      | smul s _ _ ih => obtain ⟨x, hx⟩ := ih; exact ⟨s • x, by rw [hx]; ext r c; simp [vecMulVec]; ring⟩
    have h_contra : ∀ z : Fin 2 → K, ∃ w : Fin 2 → K, vecMulVec w_B z = vecMulVec w v_A := fun z =>
      h_span_form _ (hann_eq_row ▸ hcol_in z)
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hvA
    let z₁ : Fin 2 → K := if c₀ = 0 then Pi.single 1 1 else Pi.single 0 1
    have hz₁_not : z₁ ∉ Submodule.span K ({v_A} : Set (Fin 2 → K)) := fun hm => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      have h0 : c * v_A c₀ = z₁ c₀ := congrFun hc c₀
      have h1 : c * v_A (c₀ + 1) = z₁ (c₀ + 1) := congrFun hc (c₀ + 1)
      fin_cases c₀ <;> simp [z₁, Pi.single_apply] at h0 h1 <;>
        exact (one_ne_zero : (1 : K) ≠ 0) (h1.symm.trans (by rw [h0.resolve_right (by simpa using hc₀), zero_mul]))
    obtain ⟨w, hw⟩ := h_contra z₁
    apply hz₁_not; rw [Submodule.mem_span_singleton]
    have hwa := congrFun hw a₀
    refine ⟨(w_B a₀)⁻¹ * w a₀, funext fun c => ?_⟩
    have hc := congrFun hwa c
    change w_B a₀ * z₁ c = w a₀ * v_A c at hc
    rw [Pi.smul_apply, smul_eq_mul, mul_comm ((w_B a₀)⁻¹ * w a₀) (v_A c)]
    calc v_A c * ((w_B a₀)⁻¹ * w a₀) = (w_B a₀)⁻¹ * (w a₀ * v_A c) := by ring
      _ = (w_B a₀)⁻¹ * (w_B a₀ * z₁ c) := by rw [hc]
      _ = z₁ c := by rw [← mul_assoc, inv_mul_cancel₀ hab₀, one_mul]
  · -- h = 3: |J_off| = 1, finrank T_22 ≥ 1, nonzero C2 ∈ T_22 has rank ≥ 2 on (A2, B2)
    have hcard1 : Fintype.card J_off = 1 := by omega
    have hT_ne : T_22 ≠ ⊥ := fun hb => by
      have ht : 1 ≤ finrank K T_22 := by omega
      rw [hb, finrank_bot] at ht; omega
    obtain ⟨C2, hC2_mem, hC2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, C2 a b ≠ 0 := by by_contra! h0; exact hC2_ne (Matrix.ext fun r c => h0 r c)
    obtain ⟨j_one⟩ := Fintype.card_pos_iff.mp hJoff_pos
    have hJoff_sub : Subsingleton J_off := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have h1 : ∀ A2 B2 : Matrix (Fin 2) (Fin 2) K,
        trace (C2 * B2 * A2) = trace (a_mat2 (alg.U j_one.1.1) * A2) *
          (trace (p_mat2 (alg.V j_one.1.1) * B2) * trace (q_mat2 (alg.W j_one.1.1) * C2)) := fun A2 B2 => by
      rw [hker222 A2 B2 C2 hC2_mem, Fintype.sum_subsingleton _ j_one]; ring
    let fA : Matrix (Fin 2) (Fin 2) K → K := fun A2 => trace (a_mat2 (alg.U j_one.1.1) * A2)
    let gB : Matrix (Fin 2) (Fin 2) K → K := fun B2 => trace (p_mat2 (alg.V j_one.1.1) * B2) * trace (q_mat2 (alg.W j_one.1.1) * C2)
    have htr22 : ∀ p q : Fin 2, trace (C2 * Matrix.single b q 1 * Matrix.single p a 1) = if p = q then C2 a b else 0 := fun p q => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi.symm]) (fun hm => False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single p (fun j _ hj => by simp [hj.symm]) (fun hm => False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single b (fun k _ hk => by simp [hk.symm]) (fun hm => False.elim (hm (Finset.mem_univ _)))]
      by_cases h : p = q <;> simp [h, eq_comm]
    have h00 : C2 a b = fA (Matrix.single 0 a 1) * gB (Matrix.single b 0 1) := by rw [← h1, htr22 0 0]; simp
    have h11 : C2 a b = fA (Matrix.single 1 a 1) * gB (Matrix.single b 1 1) := by rw [← h1, htr22 1 1]; simp
    have h01 : (0 : K) = fA (Matrix.single 0 a 1) * gB (Matrix.single b 1 1) := by rw [← h1, htr22 0 1]; simp
    have h10 : (0 : K) = fA (Matrix.single 1 a 1) * gB (Matrix.single b 0 1) := by rw [← h1, htr22 1 0]; simp
    apply mul_ne_zero hab hab; calc C2 a b * C2 a b
        = (fA (Matrix.single 0 a 1) * gB (Matrix.single b 0 1)) * (fA (Matrix.single 1 a 1) * gB (Matrix.single b 1 1)) := by rw [← h00, ← h11]
      _ = (fA (Matrix.single 0 a 1) * gB (Matrix.single b 1 1)) * (fA (Matrix.single 1 a 1) * gB (Matrix.single b 0 1)) := by ring
      _ = 0 := by rw [← h01, ← h10, mul_zero]

private lemma cross_eight_normalized_impossible_w64 [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (hm8 : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}.ncard = 8)
    (hVW_I : ∀ i ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0},
      (∀ r : Fin 3, alg.V i r 2 = 0) ∧ (∀ c : Fin 3, alg.W i 2 c = 0))
    (hVW_J : ∀ j ∈ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}ᶜ,
      (∀ c : Fin 2, alg.V j 0 c.castSucc = 0) ∧ (∀ r : Fin 2, alg.W j r.castSucc 0 = 0)) :
    False := by
  classical
  let I_set : Set I := {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg.U i r c = 0}
  let J : Set I := I_setᶜ
  have hJ13 : Fintype.card J = 13 := by
    have hs := I_set.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card, hl, hm8] at hs
    change 8 + J.ncard = 21 at hs; rw [← Set.fintypeCard_eq_ncard J] at hs; omega
  have he_nz : ∀ j : J, (fun r : Fin 3 => alg.V j.1 r 2) ≠ 0 := fun j hz => by
    obtain ⟨r, hr⟩ := cross_eight_j_col2_nonzero_w64 alg hl hm8 (fun i hi => (hVW_I i hi).1)
      (fun k hk => (hVW_J k hk).1) j.1 j.2
    exact hr (congrFun hz r)
  have hf_nz : ∀ j : J, (fun c : Fin 3 => alg.W j.1 2 c) ≠ 0 := by
    let algR := alg.reflect
    have hI_eq : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0} = I_set := by
      ext i; simp only [Set.mem_setOf_eq, algR, ExactAlgorithm.reflect, Coefficients.reflect, Matrix.transpose_apply]
      exact ⟨fun h r c hr hc => h c r hc hr, fun h r c hr hc => h c r hc hr⟩
    have hm8R : {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → algR.U i r c = 0}.ncard = 8 := hI_eq ▸ hm8
    have hVR := cross_eight_j_col2_nonzero_w64 algR hl hm8R
      (fun i hi r => (hVW_I i (show i ∈ I_set from by simpa [I_set, hI_eq] using hi)).2 r)
      (fun k hk c => (hVW_J k (show k ∈ J from by simpa [J, hI_eq] using hk)).2 c)
    intro j hz
    obtain ⟨c, hc⟩ := hVR j.1 (by simpa [hI_eq] using j.2)
    exact hc (congrFun hz c)
  -- Pick generic b_unit, c_unit ∈ Fin 3 → K over [Infinite K]
  let formV : J → (Fin 3 → K) →ₗ[K] K := fun j =>
    { toFun := fun b => (fun r => alg.V j.1 r 2) ⬝ᵥ b, map_add' := dotProduct_add _, map_smul' := fun r b => dotProduct_smul r _ b }
  obtain ⟨b_unit, _, hb_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (⊤ : Submodule K (Fin 3 → K)) formV fun j =>
    let ⟨b, hb⟩ := exists_dotProduct_eq_one (fun r => alg.V j.1 r 2) (he_nz j)
    ⟨b, Submodule.mem_top, by change (fun r => alg.V j.1 r 2) ⬝ᵥ b ≠ 0; rw [dotProduct_comm, hb]; exact one_ne_zero⟩
  let formW : J → (Fin 3 → K) →ₗ[K] K := fun j =>
    { toFun := fun c => (fun r => alg.W j.1 2 r) ⬝ᵥ c, map_add' := dotProduct_add _, map_smul' := fun r c => dotProduct_smul r _ c }
  obtain ⟨c_unit, _, hc_nz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (⊤ : Submodule K (Fin 3 → K)) formW fun j =>
    let ⟨c, hc⟩ := exists_dotProduct_eq_one (fun r => alg.W j.1 2 r) (hf_nz j)
    ⟨c, Submodule.mem_top, by change (fun r => alg.W j.1 2 r) ⬝ᵥ c ≠ 0; rw [dotProduct_comm, hc]; exact one_ne_zero⟩
  let e_sc : J → K := fun j => (fun r => alg.V j.1 r 2) ⬝ᵥ b_unit
  let f_sc : J → K := fun j => (fun r => alg.W j.1 2 r) ⬝ᵥ c_unit
  let u_J : J → Matrix (Fin 3) (Fin 3) K := fun j => (e_sc j * f_sc j) • alg.U j.1
  let p_til : J → Matrix (Fin 2) (Fin 2) K := fun j => (e_sc j)⁻¹ • p_mat2 (alg.V j.1)
  let q_til : J → Matrix (Fin 2) (Fin 2) K := fun j => (f_sc j)⁻¹ • q_mat2 (alg.W j.1)
  -- Injectivity of U_map : Mat_3(K) →ₗ[K] (J → K)
  let U_map : Matrix (Fin 3) (Fin 3) K →ₗ[K] (J → K) :=
    { toFun := fun A j => trace (u_J j * A)
      map_add' := fun _ _ => funext fun _ => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun _ _ => funext fun _ => by simp [Matrix.mul_smul, trace_smul] }
  have hU_inj : Function.Injective U_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro A hA
    ext r c
    have hlhs : trace (vecMulVec (Pi.single c (1 : K)) (Pi.single (2 : Fin 3) (1 : K)) *
        vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K)) * A) = A r c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply]
      rw [Finset.sum_eq_single c (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi]) (fun hm => False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single r (fun j _ hj => by simp [hj]) (fun hm => False.elim (hm (Finset.mem_univ _))),
        Finset.sum_eq_single 2 (fun k _ hk => by simp [hk]) (fun hm => False.elim (hm (Finset.mem_univ _)))]; simp
    have h0 := alg.trace_identity A (vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K)))
      (vecMulVec (Pi.single c (1 : K)) (Pi.single (2 : Fin 3) (1 : K)))
    rw [hlhs] at h0; rw [h0]; apply Finset.sum_eq_zero; intro i _
    by_cases hiI : i ∈ I_set
    · have hV0 : trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) (Pi.single r (1 : K))) = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
        simp [(hVW_I i hiI).1]
      rw [hV0, mul_zero, zero_mul]
    · have hU0 : trace (u_J ⟨i, hiI⟩ * A) = 0 := congrFun (LinearMap.mem_ker.mp hA) ⟨i, hiI⟩
      have hU0' : trace (alg.U i * A) = 0 := by
        change trace (((e_sc ⟨i, hiI⟩ * f_sc ⟨i, hiI⟩) • alg.U i) * A) = 0 at hU0
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul] at hU0
        exact (mul_eq_zero.mp hU0).resolve_left (mul_ne_zero (hb_nz ⟨i, hiI⟩) (hc_nz ⟨i, hiI⟩))
      rw [hU0', zero_mul, zero_mul]
  let evalU := evalMat3_w64 U_map
  have hevU_ker4 : finrank K evalU.ker = 4 := by
    have hd := evalMat3_ker_dim_w64 U_map hU_inj
    rw [hJ13] at hd; omega
  -- P_map, Q_map : Mat_2(K) →ₗ[K] evalU.ker
  have hP_ker : ∀ B2 : Matrix (Fin 2) (Fin 2) K, (fun j : J => trace (p_til j * B2)) ∈ evalU.ker := fun B2 => by
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro A
    have h0 := alg.trace_identity A (B_in2 B2) (vecMulVec c_unit (Pi.single (2 : Fin 3) (1 : K)))
    have hlhs : trace (vecMulVec c_unit (Pi.single (2 : Fin 3) (1 : K)) * B_in2 B2 * A) = 0 := by
      have hCB : vecMulVec c_unit (Pi.single (2 : Fin 3) (1 : K)) * B_in2 B2 = 0 := by
        ext r s; simp [Matrix.mul_apply, vecMulVec, Pi.single_apply, B_in2, Fin.sum_univ_three]
      rw [hCB, Matrix.zero_mul, Matrix.trace_zero]
    rw [hlhs] at h0
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
        trace (alg.U i * A) * trace (alg.V i * B_in2 B2) * trace (alg.W i * vecMulVec c_unit (Pi.single (2 : Fin 3) (1 : K)))) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
        have hW0 : trace (alg.W i * vecMulVec c_unit (Pi.single (2 : Fin 3) (1 : K))) = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
          simp [(hVW_I i hiI).2]
        rw [hW0, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), h_not, add_zero] at h0
    change (∑ j : J, trace (p_til j * B2) * trace (u_J j * A)) = 0
    refine (Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => by
        have hW : trace (alg.W j.1 * vecMulVec c_unit (Pi.single (2 : Fin 3) (1 : K))) = f_sc j := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three, f_sc, dotProduct]; simp
        rw [trace_V_B_in2_w64, hW]; simp only [p_til, u_J, Matrix.smul_mul, trace_smul, smul_eq_mul]
        rw [show ((e_sc j)⁻¹ * trace (p_mat2 (alg.V j.1) * B2)) * ((e_sc j * f_sc j) * trace (alg.U j.1 * A)) =
          ((e_sc j)⁻¹ * e_sc j) * (trace (alg.U j.1 * A) * trace (p_mat2 (alg.V j.1) * B2) * f_sc j) from by ring,
          inv_mul_cancel₀ (show e_sc j ≠ 0 from hb_nz j), one_mul]).trans h0.symm
  have hQ_ker : ∀ C2 : Matrix (Fin 2) (Fin 2) K, (fun j : J => trace (q_til j * C2)) ∈ evalU.ker := fun C2 => by
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro A
    have h0 := alg.trace_identity A (vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b_unit) (C_in2 C2)
    have hlhs : trace (C_in2 C2 * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b_unit * A) = 0 := by
      have hCB : C_in2 C2 * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b_unit = 0 := by
        ext r s; simp [Matrix.mul_apply, C_in2, vecMulVec, Pi.single_apply, Fin.sum_univ_three]
      rw [hCB, Matrix.zero_mul, Matrix.trace_zero]
    rw [hlhs] at h0
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
        trace (alg.U i * A) * trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b_unit) * trace (alg.W i * C_in2 C2)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
        have hV0 : trace (alg.V i * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b_unit) = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply, Fin.sum_univ_three]
          simp [(hVW_I i hiI).1]
        rw [hV0, mul_zero, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), h_not, add_zero] at h0
    change (∑ j : J, trace (q_til j * C2) * trace (u_J j * A)) = 0
    refine (Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => by
        have hV : trace (alg.V j.1 * vecMulVec (Pi.single (2 : Fin 3) (1 : K)) b_unit) = e_sc j := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, Pi.single_apply,
            Fin.sum_univ_three, e_sc, dotProduct]
          simp
        rw [trace_W_C_in2_w64, hV]
        simp only [q_til, u_J, Matrix.smul_mul, trace_smul, smul_eq_mul]
        calc ((f_sc j)⁻¹ * trace (q_mat2 (alg.W j.1) * C2)) * ((e_sc j * f_sc j) * trace (alg.U j.1 * A))
            = ((f_sc j)⁻¹ * f_sc j) * (trace (alg.U j.1 * A) * e_sc j * trace (q_mat2 (alg.W j.1) * C2)) := by ring
          _ = trace (alg.U j.1 * A) * e_sc j * trace (q_mat2 (alg.W j.1) * C2) := by
              rw [inv_mul_cancel₀ (show f_sc j ≠ 0 from hc_nz j), one_mul]).trans h0.symm
  have h222 : ∀ A2 B2 C2 : Matrix (Fin 2) (Fin 2) K,
      trace (C2 * B2 * A2) = ∑ j : J, trace (u_J j * A_in2 A2) * trace (p_til j * B2) * trace (q_til j * C2) := by
    intro A2 B2 C2
    have h0 := alg.trace_identity (A_in2 A2) (B_in2 B2) (C_in2 C2)
    rw [trace_C2B2A2_eq_w64] at h0; rw [h0]
    have h_not : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ J),
        trace (alg.U i * A_in2 A2) * trace (alg.V i * B_in2 B2) * trace (alg.W i * C_in2 C2)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hiI : i ∈ I_set := not_not.mp (Finset.mem_filter.mp hi).2
        have hU0 : trace (alg.U i * A_in2 A2) = 0 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A_in2, Matrix.of_apply, Fin.sum_univ_three]
          simp [hiI 1 1 (by decide) (by decide), hiI 1 2 (by decide) (by decide), hiI 2 1 (by decide) (by decide), hiI 2 2 (by decide) (by decide)]
        rw [hU0, zero_mul, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ J), h_not, add_zero]
    exact (Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun j _ => by
        simp only [u_J, p_til, q_til, Matrix.smul_mul, trace_smul, smul_eq_mul,
          trace_U_A_in2_w64, trace_V_B_in2_w64, trace_W_C_in2_w64]
        calc ((e_sc j * f_sc j) * trace (a_mat2 (alg.U j.1) * A2)) *
              ((e_sc j)⁻¹ * trace (p_mat2 (alg.V j.1) * B2)) * ((f_sc j)⁻¹ * trace (q_mat2 (alg.W j.1) * C2))
            = ((e_sc j * (e_sc j)⁻¹) * (f_sc j * (f_sc j)⁻¹)) *
              (trace (a_mat2 (alg.U j.1) * A2) * trace (p_mat2 (alg.V j.1) * B2) * trace (q_mat2 (alg.W j.1) * C2)) := by ring
          _ = trace (a_mat2 (alg.U j.1) * A2) * trace (p_mat2 (alg.V j.1) * B2) * trace (q_mat2 (alg.W j.1) * C2) := by
              rw [mul_inv_cancel₀ (show e_sc j ≠ 0 from hb_nz j), mul_inv_cancel₀ (show f_sc j ≠ 0 from hc_nz j), one_mul, one_mul]).symm
  let P_map : Matrix (Fin 2) (Fin 2) K →ₗ[K] evalU.ker :=
    { toFun := fun B2 => ⟨fun j => trace (p_til j * B2), hP_ker B2⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by simp [Matrix.mul_add, trace_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by simp [Matrix.mul_smul, trace_smul]) }
  let Q_map : Matrix (Fin 2) (Fin 2) K →ₗ[K] evalU.ker :=
    { toFun := fun C2 => ⟨fun j => trace (q_til j * C2), hQ_ker C2⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => by simp [Matrix.mul_add, trace_add])
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by simp [Matrix.mul_smul, trace_smul]) }
  have hP_inj : Function.Injective P_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro B2 hB2
    have h_all : ∀ C2 : Matrix (Fin 2) (Fin 2) K, trace (C2 * B2 * 1) = 0 := fun C2 => by
      rw [h222 1 B2 C2]; exact Finset.sum_eq_zero fun j _ =>
        by rw [(show trace (p_til j * B2) = 0 from congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hB2)) j), mul_zero, zero_mul]
    ext r c; have h1 := h_all (Matrix.single c r 1)
    fin_cases r <;> fin_cases c <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, Fin.mk.injEq] at h1 ⊢ <;> exact h1
  have hQ_inj : Function.Injective Q_map := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro C2 hC2
    have h_all : ∀ B2 : Matrix (Fin 2) (Fin 2) K, trace (C2 * B2 * 1) = 0 := fun B2 => by
      rw [h222 1 B2 C2]; exact Finset.sum_eq_zero fun j _ =>
        by rw [(show trace (q_til j * C2) = 0 from congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hC2)) j), mul_zero]
    ext r c; have h1 := h_all (Matrix.single c r 1)
    fin_cases r <;> fin_cases c <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, Fin.mk.injEq] at h1 ⊢ <;> exact h1
  let eP : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] evalU.ker := LinearEquiv.ofBijective P_map ⟨hP_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, hevU_ker4])).mp hP_inj⟩
  let eQ : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] evalU.ker := LinearEquiv.ofBijective Q_map ⟨hQ_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_matrix, finrank_self, Fintype.card_fin, hevU_ker4])).mp hQ_inj⟩
  let L : Matrix (Fin 2) (Fin 2) K ≃ₗ[K] Matrix (Fin 2) (Fin 2) K := eQ.trans eP.symm
  let B2_bas : (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) K := fun x => Matrix.single x.2 x.1 (1 : K)
  let V_mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := Matrix.of fun z y => (L.symm (B2_bas y)) z.1 z.2
  have hV_unit : IsUnit V_mat := by
    have hB_li : LinearIndependent K B2_bas := by
      rw [Fintype.linearIndependent_iff]; intro f hf x
      have hx := congrFun (congrFun hf x.2) x.1
      simp only [B2_bas, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.zero_apply] at hx
      rwa [Finset.sum_eq_single x (fun c _ hc => mul_eq_zero_of_right _ (if_neg fun h => hc (Prod.ext h.2 h.1)))
        (fun hm => False.elim (hm (Finset.mem_univ x))), if_pos ⟨rfl, rfl⟩, mul_one] at hx
    have hL_li : LinearIndependent K (fun y : Fin 2 × Fin 2 => L.symm (B2_bas y)) := hB_li.map' L.symm.toLinearMap L.symm.ker
    have hinj : Function.Injective V_mat.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
      have hsum : (∑ y : Fin 2 × Fin 2, w y • L.symm (B2_bas y)) = 0 := by
        ext a b
        have hab := congrFun (LinearMap.mem_ker.mp hw) (a, b)
        simpa [V_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hab
      ext y; exact Fintype.linearIndependent_iff.mp hL_li w hsum y
    exact isUnit_of_mulVec_injective_w64 V_mat hinj
  have hsym : ∀ M : Matrix (Fin 2) (Fin 2) K, ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) * crossBlockMat M * V_mat).IsSymm := fun M => by
    have h_entry : ∀ x y : Fin 2 × Fin 2, ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) * crossBlockMat M * V_mat) x y =
        trace ((L.symm (B2_bas y)) * B2_bas x * M) := fun x y => by
      rw [Matrix.one_mul]
      have hC_dec : L.symm (B2_bas y) = ∑ z : Fin 2 × Fin 2, V_mat z y • Matrix.single z.1 z.2 (1 : K) := by
        ext r c; simp only [V_mat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        rw [Finset.sum_eq_single (r, c) (fun z _ hz => mul_eq_zero_of_right _ (if_neg fun h => hz (Prod.ext h.1 h.2)))
          (fun hm => False.elim (hm (Finset.mem_univ _))), if_pos ⟨rfl, rfl⟩, mul_one]
      conv_rhs => rw [hC_dec, Matrix.sum_mul, Matrix.sum_mul, trace_sum]
      rw [Matrix.mul_apply]; simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun z _ => ?_
      have htr : trace (Matrix.single z.1 z.2 (1 : K) * B2_bas x * M) = crossBlockMat M x z := by
        simp only [B2_bas, crossBlockMat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single z.1 (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi.symm]) (fun hm => False.elim (hm (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single x.1 (fun j _ hj => by simp [hj.symm]) (fun hm => False.elim (hm (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single z.2 (fun k _ hk => by simp [hk.symm]) (fun hm => False.elim (hm (Finset.mem_univ _)))]
        by_cases h : x.2 = z.2 <;> simp [h, eq_comm]
      rw [htr, mul_comm]
    have h_sym_sum : ∀ x y : Fin 2 × Fin 2, trace ((L.symm (B2_bas y)) * B2_bas x * M) =
        ∑ j : J, trace (u_J j * A_in2 M) * trace (p_til j * B2_bas x) * trace (p_til j * B2_bas y) := fun x y => by
      rw [h222 M (B2_bas x) (L.symm (B2_bas y))]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hQL : trace (q_til j * L.symm (B2_bas y)) = trace (p_til j * B2_bas y) :=
        congrFun (congrArg Subtype.val (by simp [L] : eQ (L.symm (B2_bas y)) = eP (B2_bas y))) j
      rw [hQL]
    ext x y; simp only [Matrix.transpose_apply, h_entry, h_sym_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  exact cross_capacity_symmetric_factor_impossible 1 V_mat isUnit_one hV_unit hsym

/-- **`[Infinite K]` Cross-Capacity `≤ 7` (`cross_capacity.md`)**. -/
theorem cross_subspace_capacity_le_seven [Infinite K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (hl : Fintype.card I = 21)
    (x₀ z₁ : Fin 3 → K) (hx₀ : x₀ ≠ 0) (hz₁ : z₁ ≠ 0) :
    {i : I | alg.W i ∈ crossSubspace x₀ z₁}.ncard ≤ 7 := by
  by_contra! hge8
  obtain ⟨alg1, hset_eq⟩ := cross_capacity_norm_unit_w64 alg x₀ z₁ hx₀ hz₁
  have h8 : 8 ≤ {i : I | ∀ r c : Fin 3, r ≠ 0 → c ≠ 0 → alg1.U i r c = 0}.ncard := hset_eq ▸ hge8
  obtain ⟨hm8, hu1, hv1⟩ := cross_ge_eight_forces_eight_one_one_w64 alg1 hl h8
  obtain ⟨alg2, hm8', hVW_I, hVW_J⟩ := cross_eight_norm_z_w64 alg1 hl hm8 hu1 hv1
  exact cross_eight_normalized_impossible_w64 alg2 hl hm8' hVW_I hVW_J

end CrossEightW64

end MMRank.ExactAlgorithm
