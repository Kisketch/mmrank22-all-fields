import MMRank.BaseChange
import MMRank.FixedColumnSpace
import MMRank.RestrictedInputs
import MMRank.AlgorithmReflection
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped BigOperators

section DualPairFin3

variable {K : Type*} [Field K]

/-- Any linearly independent pair `![x₀, x₁]` in `Fin 3 → K` admits dual covectors `x'₀, x'₁`
    satisfying `x'ₜ ⬝ᵥ xₛ = δₜₛ`, over every `[Field K]` (characteristic-free). -/
lemma exists_dual_pair_fin3
    (x₀ x₁ : Fin 3 → K) (hli : LinearIndependent K ![x₀, x₁]) :
    ∃ x'₀ x'₁ : Fin 3 → K,
      x'₀ ⬝ᵥ x₀ = 1 ∧ x'₀ ⬝ᵥ x₁ = 0 ∧ x'₁ ⬝ᵥ x₀ = 0 ∧ x'₁ ⬝ᵥ x₁ = 1 := by
  let S : Submodule K (Fin 3 → K) := Submodule.span K (Set.range ![x₀, x₁])
  have hx₀S : x₀ ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hx₁S : x₁ ∈ S := Submodule.subset_span ⟨1, rfl⟩
  let bS : Basis (Fin 2) K S := Basis.span hli
  have hb0 : (bS 0 : Fin 3 → K) = x₀ := congrArg Subtype.val (Basis.span_apply hli (0 : Fin 2))
  have hb1 : (bS 1 : Fin 3 → K) = x₁ := congrArg Subtype.val (Basis.span_apply hli (1 : Fin 2))
  have hb0_sub : bS 0 = ⟨x₀, hx₀S⟩ := Subtype.ext hb0
  have hb1_sub : bS 1 = ⟨x₁, hx₁S⟩ := Subtype.ext hb1
  obtain ⟨φ₀, hφ₀⟩ := (bS.coord 0).exists_extend
  obtain ⟨φ₁, hφ₁⟩ := (bS.coord 1).exists_extend
  let vecOfForm : ((Fin 3 → K) →ₗ[K] K) → (Fin 3 → K) :=
    fun ψ j => ψ (Pi.single j 1)
  have hdot_form : ∀ (ψ : (Fin 3 → K) →ₗ[K] K) (v : Fin 3 → K),
      vecOfForm ψ ⬝ᵥ v = ψ v := by
    intro ψ v
    have hv : v = ∑ j : Fin 3, v j • Pi.single j (1 : K) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hv]
    simp [vecOfForm, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hφ₀_apply : ∀ z : S, φ₀ z.1 = bS.coord 0 z := fun z =>
    LinearMap.congr_fun hφ₀ z
  have hφ₁_apply : ∀ z : S, φ₁ z.1 = bS.coord 1 z := fun z =>
    LinearMap.congr_fun hφ₁ z
  refine ⟨vecOfForm φ₀, vecOfForm φ₁, ?_, ?_, ?_, ?_⟩
  · rw [hdot_form, show x₀ = (⟨x₀, hx₀S⟩ : S).1 from rfl, hφ₀_apply, ← hb0_sub]
    simp [Basis.coord_apply]
  · rw [hdot_form, show x₁ = (⟨x₁, hx₁S⟩ : S).1 from rfl, hφ₀_apply, ← hb1_sub]
    simp [Basis.coord_apply]
  · rw [hdot_form, show x₀ = (⟨x₀, hx₀S⟩ : S).1 from rfl, hφ₁_apply, ← hb0_sub]
    simp [Basis.coord_apply]
  · rw [hdot_form, show x₁ = (⟨x₁, hx₁S⟩ : S).1 from rfl, hφ₁_apply, ← hb1_sub]
    simp [Basis.coord_apply]

/-- Given two linearly independent vectors `μ₀, μ₁ : Fin 3 → K`, at least one standard basis
    vector `Pi.single k_star 1` (`k_star : Fin 3`) completes `![μ₀, μ₁, Pi.single k_star 1]`
    to an invertible matrix `M ∈ (Matrix (Fin 3) (Fin 3) K)ˣ`. -/
lemma exists_unit_matrix_with_standard_third_row
    (μ₀ μ₁ : Fin 3 → K) (hli : LinearIndependent K ![μ₀, μ₁]) :
    ∃ (k_star : Fin 3) (M : (Matrix (Fin 3) (Fin 3) K)ˣ),
      (↑M : Matrix (Fin 3) (Fin 3) K) 0 = μ₀ ∧
      (↑M : Matrix (Fin 3) (Fin 3) K) 1 = μ₁ ∧
      (↑M : Matrix (Fin 3) (Fin 3) K) 2 = Pi.single k_star (1 : K) := by
  let S : Submodule K (Fin 3 → K) := Submodule.span K (Set.range ![μ₀, μ₁])
  have hS2 : finrank K S = 2 := by
    simpa [S] using finrank_span_eq_card hli
  have hex_k : ∃ k_star : Fin 3, Pi.single k_star (1 : K) ∉ S := by
    by_contra hall
    have hall' : ∀ k : Fin 3, Pi.single k (1 : K) ∈ S := fun k =>
      Classical.not_not.mp fun hk => hall ⟨k, hk⟩
    have htop : S = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ k : Fin 3, v k • Pi.single k (1 : K) := by
        ext k; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem S fun k _ => Submodule.smul_mem S (v k) (hall' k)
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hS2
    omega
  obtain ⟨k_star, hk_not⟩ := hex_k
  let e_star : Fin 3 → K := Pi.single k_star (1 : K)
  let rows : Fin 3 → (Fin 3 → K) := ![μ₀, μ₁, e_star]
  have hli3 : LinearIndependent K rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • μ₀ + c 1 • μ₁ + c 2 • e_star = 0 := by
      simpa [rows, Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hc2_ne
      apply hk_not
      have heq : e_star = (-(c 2)⁻¹ * c 0) • μ₀ + (-(c 2)⁻¹ * c 1) • μ₁ := by
        ext j
        have hj := congrFun hc' j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        have hj' : c 2 * e_star j = -(c 0 * μ₀ j + c 1 * μ₁ j) := by
          linear_combination hj
        calc
          e_star j = (c 2)⁻¹ * (c 2 * e_star j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc2_ne, one_mul]
          _ = (c 2)⁻¹ * (-(c 0 * μ₀ j + c 1 * μ₁ j)) := by
            rw [hj']
          _ = (-(c 2)⁻¹ * c 0) * μ₀ j + (-(c 2)⁻¹ * c 1) * μ₁ j := by ring
      change e_star ∈ S
      rw [heq]
      exact Submodule.add_mem S
        (Submodule.smul_mem S _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem S _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [hc2, zero_smul, add_zero] at hc'
    have h01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1] (by
      simpa [Fin.sum_univ_two] using hc')
    intro i
    fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  let M_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of rows
  have hker : M_mat.vecMulLinear.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ i : Fin 3, c i • rows i = 0 := by
      ext j
      simpa [M_mat, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congrFun hc j
    ext i
    exact Fintype.linearIndependent_iff.mp hli3 c hsum i
  have hinj : Function.Injective M_mat.vecMulLinear :=
    LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective M_mat.vecMulLinear :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e_lin : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofBijective M_mat.vecMulLinear hbij
  let N_mat : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i => e_lin.symm (Pi.single i (1 : K))
  have hNM : N_mat * M_mat = 1 := by
    ext i j
    have hi : M_mat.vecMulLinear (e_lin.symm (Pi.single i (1 : K))) = Pi.single i (1 : K) :=
      e_lin.apply_symm_apply (Pi.single i (1 : K))
    simpa [N_mat, M_mat, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun hi j
  have hMN : M_mat * N_mat = 1 := mul_eq_one_comm.mp hNM
  refine ⟨k_star, ⟨M_mat, N_mat, hMN, hNM⟩, ?_, ?_, ?_⟩ <;> rfl

end DualPairFin3

section Leaf2RankOneBasisChange

variable {K I : Type*} [Field K] [Fintype I]

private lemma vecMul_vecMulVec_mul_ep
    (x' x f : Fin 3 → K) (B : Matrix (Fin 3) (Fin 3) K) :
    x' ᵥ* (vecMulVec x f * B) = (x' ⬝ᵥ x) • (f ᵥ* B) := by
  ext j
  simp only [Matrix.vecMul, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma vecMul_vecMulVec_ep (x' x u : Fin 3 → K) :
    x' ᵥ* vecMulVec x u = (x' ⬝ᵥ x) • u := by
  ext j
  simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma vecMul_add_ep (x' : Fin 3 → K) (A B : Matrix (Fin 3) (Fin 3) K) :
    x' ᵥ* (A + B) = x' ᵥ* A + x' ᵥ* B := by
  ext j
  simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]

private lemma trace_vecMulVec_mul_vecMulVec_ep (x u u' x' : Fin 3 → K) :
    trace (vecMulVec x u * vecMulVec u' x') = (x' ⬝ᵥ x) * (u ⬝ᵥ u') := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma trace_smul_ep (c : K) (M : Matrix (Fin 3) (Fin 3) K) :
    trace (c • M) = c * trace M := by
  simp [trace_smul]

/-- **Off-Row Slice Vanishing (`RT009_FIX_P0_LE6_ALL8LEAVES_PROOF.md` §2.4 eq (2))**:
    Evaluating `alg` at the basic rank-1 row test `ξ_s = vecMulVec x_s f_s` supported on `G`
    and contracting the output row with `x'_{1-s}` (`x'_{1-s} ⬝ᵥ x_s = 0`, `x'_{1-s} ⬝ᵥ x_{1-s} = 1`)
    proves that the off-row weighted `V`-sum across the three mixed labels vanishes identically. -/
theorem rt_p02_off_row_vanishing
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G I_same : Set I)
    (x_same x_off x'_off f_same u_same u_off : Fin 3 → K)
    (h_orth : x'_off ⬝ᵥ x_same = 0)
    (h_pair1 : x'_off ⬝ᵥ x_off = 1)
    (hu_off : u_off ≠ 0)
    (hξ_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x_same f_same) i = 0)
    (idx : Fin 3 → I) (hidx_inj : Function.Injective idx)
    (_hidx_G : ∀ k, idx k ∈ G)
    (_hidx_not_same : ∀ k, idx k ∉ I_same)
    (_hI_same_sub : I_same ⊆ G)
    (hI_same_pure : ∀ i ∈ I_same, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x_same)
    (hrest_zero : ∀ i ∈ G, i ∉ I_same → (∀ k, idx k ≠ i) →
      alg.toCoefficients.gamma (vecMulVec x_same f_same) i = 0)
    (lam_same lam_off : Fin 3 → K)
    (hU_mix : ∀ k : Fin 3,
      alg.U (idx k) = vecMulVec x_same (lam_same k • u_same) + vecMulVec x_off (lam_off k • u_off)) :
    (∑ k : Fin 3,
      (alg.toCoefficients.gamma (vecMulVec x_same f_same) (idx k) * lam_off k) • alg.V (idx k)) = 0 := by
  classical
  obtain ⟨j_u, hju⟩ : ∃ j : Fin 3, u_off j ≠ 0 := Function.ne_iff.mp hu_off
  ext r c
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.single c r (1 : K)
  have htrB : ∀ M : Matrix (Fin 3) (Fin 3) K, trace (M * B) = M r c := fun M => by
    fin_cases r <;> fin_cases c <;>
      simp [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
  have hex := congrArg (fun M => (x'_off ᵥ* M) j_u) (alg.rotate.exact_formula B (vecMulVec x_same f_same))
  have hlhs : (x'_off ᵥ* (vecMulVec x_same f_same * B)) j_u = 0 := by
    rw [vecMul_vecMulVec_mul_ep, h_orth, zero_smul, Pi.zero_apply]
  rw [hlhs] at hex
  change 0 = (x'_off ᵥ* ∑ i : I,
    (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec x_same f_same) i) • alg.U i) j_u at hex
  let S_mix : Finset I := Finset.univ.image idx
  have hsplit : ∀ g : I → K,
      (∑ i : I, g i) = (∑ k : Fin 3, g (idx k)) + ∑ i ∈ Finset.univ \ S_mix, g i := fun g => by
    have hs := Finset.sum_sdiff (Finset.subset_univ S_mix) (f := g)
    rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
  have hrhs_lin :
      (x'_off ᵥ* ∑ i : I,
        (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec x_same f_same) i) • alg.U i) j_u =
      ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec x_same f_same) i) *
        (x'_off ᵥ* alg.U i) j_u := by
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrhs_lin, hsplit] at hex
  have hrest_sum0 :
      (∑ i ∈ Finset.univ \ S_mix,
        (trace (alg.V i * B) * alg.toCoefficients.gamma (vecMulVec x_same f_same) i) *
          (x'_off ᵥ* alg.U i) j_u) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    by_cases hiG : i ∈ G
    · by_cases hiS : i ∈ I_same
      · obtain ⟨w, hw⟩ := hI_same_pure i hiS
        change _ * (x'_off ᵥ* alg.U i) j_u = 0
        have hUw : alg.U i = vecMulVec x_same w := hw.symm
        rw [hUw, vecMul_vecMulVec_ep, h_orth, zero_smul, Pi.zero_apply, mul_zero]
      · rw [hrest_zero i hiG hiS hnot_idx, mul_zero, zero_mul]
    · rw [hξ_supp i hiG, mul_zero, zero_mul]
  rw [hrest_sum0, add_zero] at hex
  have hmix_eval :
      (∑ k : Fin 3,
        (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma (vecMulVec x_same f_same) (idx k)) *
          (x'_off ᵥ* alg.U (idx k)) j_u) =
      (∑ k : Fin 3,
        (alg.toCoefficients.gamma (vecMulVec x_same f_same) (idx k) * lam_off k) *
          alg.V (idx k) r c) * u_off j_u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [htrB (alg.V (idx k)), hU_mix k]
    have hvec : x'_off ᵥ* (vecMulVec x_same (lam_same k • u_same) + vecMulVec x_off (lam_off k • u_off)) =
        lam_off k • u_off := by
      rw [vecMul_add_ep, vecMul_vecMulVec_ep, vecMul_vecMulVec_ep, h_orth, h_pair1,
        zero_smul, one_smul, zero_add]
    rw [hvec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmix_eval] at hex
  have hsum_rc :
      (∑ k : Fin 3,
        (alg.toCoefficients.gamma (vecMulVec x_same f_same) (idx k) * lam_off k) *
          alg.V (idx k) r c) = 0 :=
    (mul_eq_zero.mp hex.symm).resolve_right hju
  simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hsum_rc

/-- **Complete `RT-P02` Rank-1-Preserving Three-Term Basis Change (`(2, 2, 3) ↦ p' ≤ 6`)**:
    Constructs `(k_star, M, U', V')` directly from `alg` with:
    - `U' 0 = vecMulVec x₀ u₀ ∈ fixedColumnSpace x₀` (pure row `x₀`, rank `1`),
    - `U' 1 = vecMulVec x₁ u₁ ∈ fixedColumnSpace x₁` (pure row `x₁`, rank `1`),
    - `U' 2 = alg.U (idx k_star)` and `V' 2 = alg.V (idx k_star)` (**verbatim unchanged original mixed term**),
    - exact bilinear identity `hpairs` for all `r : Fin 3`,
    - exact annihilation `trace (W'_2 * C) = 0` for every `C ∈ Submodule.span K {ξ₀, ξ₁}`. -/
theorem rt_p02_three_term_rank_one_basis_change
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G I₀ I₁ : Set I) (F : Submodule K (Fin 3 → K))
    (x₀ x₁ f₀ f₁ u₀ u₁ : Fin 3 → K)
    (hx₀F : x₀ ∈ F) (hx₁F : x₁ ∈ F)
    (hli_x : LinearIndependent K ![x₀, x₁])
    (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (hξ₀_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0)
    (hξ₁_supp : ∀ i ∉ G, alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hI₀_sub : I₀ ⊆ G) (hI₁_sub : I₁ ⊆ G)
    (hI₀_card : I₀.ncard = 2) (hI₁_card : I₁.ncard = 2)
    (hI₀_pure : ∀ i ∈ I₀, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₀ ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (hI₁_pure : ∀ i ∈ I₁, alg.U i ∈ fixedColumnSpace (Q := Fin 3) x₁ ∧
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0)
    (idx : Fin 3 → I) (hidx_inj : Function.Injective idx)
    (hidx_G : ∀ k, idx k ∈ G)
    (hidx_not0 : ∀ k, idx k ∉ I₀) (hidx_not1 : ∀ k, idx k ∉ I₁)
    (hrest_hid : ∀ i ∈ G, i ∉ I₀ → i ∉ I₁ → (∀ k, idx k ≠ i) →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (lam0 lam1 : Fin 3 → K)
    (hU_mix : ∀ k : Fin 3,
      alg.U (idx k) = vecMulVec x₀ (lam0 k • u₀) + vecMulVec x₁ (lam1 k • u₁)) :
    ∃ (k_star : Fin 3) (M : (Matrix (Fin 3) (Fin 3) K)ˣ)
      (U' V' : Fin 3 → Matrix (Fin 3) (Fin 3) K),
      U' 0 = vecMulVec x₀ u₀ ∧
      U' 1 = vecMulVec x₁ u₁ ∧
      U' 2 = alg.U (idx k_star) ∧
      V' 2 = alg.V (idx k_star) ∧
      V' 0 ≠ 0 ∧ V' 1 ≠ 0 ∧
      (∀ r : Fin 3, (U' r).transpose ∈ matricesInto (S := Fin 3) F) ∧
      (∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3),
        trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k *
          (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) ∧
      (∀ C ∈ Submodule.span K ({vecMulVec x₀ f₀, vecMulVec x₁ f₁} : Set (Matrix (Fin 3) (Fin 3) K)),
        trace ((∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)) * C) = 0) := by
  classical
  obtain ⟨x'₀, x'₁, h00, h01, h10, h11⟩ := exists_dual_pair_fin3 x₀ x₁ hli_x
  let ξ₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ f₀
  let ξ₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₁ f₁
  have hoff0 : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) • alg.V (idx k)) = 0 :=
    rt_p02_off_row_vanishing alg G I₀ x₀ x₁ x'₁ f₀ u₀ u₁ h10 h11 hu₁ hξ₀_supp
      idx hidx_inj hidx_G hidx_not0 hI₀_sub (fun i hi => (hI₀_pure i hi).1)
      (fun i hiG hi0 hni => by
        by_cases hi1 : i ∈ I₁
        · exact (hI₁_pure i hi1).2
        · exact (hrest_hid i hiG hi0 hi1 hni).1)
      lam0 lam1 hU_mix
  have hoff1 : (∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) • alg.V (idx k)) = 0 :=
    rt_p02_off_row_vanishing alg G I₁ x₁ x₀ x'₀ f₁ u₁ u₀ h01 h00 hu₀ hξ₁_supp
      idx hidx_inj hidx_G hidx_not1 hI₁_sub (fun i hi => (hI₁_pure i hi).1)
      (fun i hiG hi1 hni => by
        by_cases hi0 : i ∈ I₀
        · exact (hI₀_pure i hi0).2
        · exact (hrest_hid i hiG hi0 hi1 hni).2)
      lam1 lam0 (fun k => by rw [hU_mix k, add_comm])
  let U'₀ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₀ u₀
  let U'₁ : Matrix (Fin 3) (Fin 3) K := vecMulVec x₁ u₁
  let V'₀ : Matrix (Fin 3) (Fin 3) K :=
    ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k) • alg.V (idx k)
  let V'₁ : Matrix (Fin 3) (Fin 3) K :=
    ∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k) • alg.V (idx k)
  have hU_smul : ∀ (x : Fin 3 → K) (c : K) (u : Fin 3 → K),
      vecMulVec x (c • u) = c • vecMulVec x u := fun x c u => by
    ext a b; simp [vecMulVec, smul_eq_mul, mul_left_comm]
  have hpair0 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      trace (U'₀ * A) * trace (V'₀ * B) =
      ∑ k : Fin 3, alg.toCoefficients.gamma ξ₀ (idx k) *
        (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B => by
    have hrhs :
        (∑ k : Fin 3, alg.toCoefficients.gamma ξ₀ (idx k) *
          (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) =
        trace (U'₀ * A) * trace (V'₀ * B) +
        trace (U'₁ * A) * trace ((∑ k : Fin 3, (alg.toCoefficients.gamma ξ₀ (idx k) * lam1 k) • alg.V (idx k)) * B) := by
      simp only [V'₀, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul_ep, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hU_mix k, hU_smul, hU_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        trace_add, trace_smul_ep, trace_smul_ep]
      dsimp [U'₀, U'₁]
      ring
    rw [hrhs, hoff0, Matrix.zero_mul, trace_zero, mul_zero, add_zero]
  have hpair1 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      trace (U'₁ * A) * trace (V'₁ * B) =
      ∑ k : Fin 3, alg.toCoefficients.gamma ξ₁ (idx k) *
        (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B => by
    have hrhs :
        (∑ k : Fin 3, alg.toCoefficients.gamma ξ₁ (idx k) *
          (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) =
        trace (U'₀ * A) * trace ((∑ k : Fin 3, (alg.toCoefficients.gamma ξ₁ (idx k) * lam0 k) • alg.V (idx k)) * B) +
        trace (U'₁ * A) * trace (V'₁ * B) := by
      simp only [V'₁, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul_ep, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hU_mix k, hU_smul, hU_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        trace_add, trace_smul_ep, trace_smul_ep]
      dsimp [U'₀, U'₁]
      ring
    rw [hrhs, hoff1, Matrix.zero_mul, trace_zero, mul_zero, zero_add]
  have hV0_ne : V'₀ ≠ 0 := by
    intro hV0
    have htop : (⊤ : Submodule K (Fin 3 → K)) ≤
        Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀) := by
      intro q _
      obtain ⟨B, hB⟩ := exists_vecMul_eq f₀ hf₀ q
      have hex := congrArg (fun M => x'₀ ᵥ* M) (alg.rotate.exact_formula B ξ₀)
      have hlhs : x'₀ ᵥ* (ξ₀ * B) = q := by
        dsimp [ξ₀]
        rw [vecMul_vecMulVec_mul_ep, h00, one_smul, hB]
      rw [hlhs] at hex
      change q = x'₀ ᵥ* ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i at hex
      let S_mix : Finset I := Finset.univ.image idx
      have hvec_sum :
          x'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i) =
          (∑ k : Fin 3, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₀ (idx k)) • (x'₀ ᵥ* alg.U (idx k))) +
          ∑ i ∈ Finset.univ \ S_mix,
            (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i) := by
        have hlin :
            x'₀ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • alg.U i) =
            ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i) := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin]
        have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
          (f := fun i => (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₀ i) • (x'₀ ᵥ* alg.U i))
        rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
      rw [hvec_sum] at hex
      have hmix0 :
          (∑ k : Fin 3, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₀ (idx k)) •
            (x'₀ ᵥ* alg.U (idx k))) = 0 := by
        have heq_u : ∀ k : Fin 3, x'₀ ᵥ* alg.U (idx k) = lam0 k • u₀ := fun k => by
          rw [hU_mix k, vecMul_add_ep, vecMul_vecMulVec_ep, vecMul_vecMulVec_ep,
            h00, h01, one_smul, zero_smul, add_zero]
        simp_rw [heq_u, smul_smul]
        rw [← Finset.sum_smul]
        have htr0 : (∑ k : Fin 3,
            (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₀ (idx k) * lam0 k)) =
            trace (V'₀ * B) := by
          simp only [V'₀, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul_ep]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [htr0, hV0, Matrix.zero_mul, trace_zero, zero_smul]
      rw [hmix0, zero_add] at hex
      rw [hex]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      by_cases hi0 : i ∈ I₀
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi0, rfl⟩)
      · have hγ0 : alg.toCoefficients.gamma ξ₀ i = 0 := by
          by_cases hiG : i ∈ G
          · by_cases hi1 : i ∈ I₁
            · exact (hI₁_pure i hi1).2
            · exact (hrest_hid i hiG hi0 hi1 hnot_idx).1
          · exact hξ₀_supp i hiG
        rw [hγ0, mul_zero, zero_smul]
        exact Submodule.zero_mem _
    have hdim3 : 3 ≤ finrank K (Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀)) := by
      have hm := Submodule.finrank_mono htop
      simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hm
    have hdim2 : finrank K (Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀)) ≤ 2 := by
      have hle : finrank K (Submodule.span K ((fun i => x'₀ ᵥ* alg.U i) '' I₀)) ≤
          ((fun i => x'₀ ᵥ* alg.U i) '' I₀).ncard := by
        simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
          (finrank_span_le_card (R := K) ((fun i => x'₀ ᵥ* alg.U i) '' I₀))
      exact (hle.trans Set.ncard_image_le).trans hI₀_card.le
    omega
  have hV1_ne : V'₁ ≠ 0 := by
    intro hV1
    have htop : (⊤ : Submodule K (Fin 3 → K)) ≤
        Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁) := by
      intro q _
      obtain ⟨B, hB⟩ := exists_vecMul_eq f₁ hf₁ q
      have hex := congrArg (fun M => x'₁ ᵥ* M) (alg.rotate.exact_formula B ξ₁)
      have hlhs : x'₁ ᵥ* (ξ₁ * B) = q := by
        dsimp [ξ₁]
        rw [vecMul_vecMulVec_mul_ep, h11, one_smul, hB]
      rw [hlhs] at hex
      change q = x'₁ ᵥ* ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i at hex
      let S_mix : Finset I := Finset.univ.image idx
      have hvec_sum :
          x'₁ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i) =
          (∑ k : Fin 3, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k)) • (x'₁ ᵥ* alg.U (idx k))) +
          ∑ i ∈ Finset.univ \ S_mix,
            (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i) := by
        have hlin :
            x'₁ ᵥ* (∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • alg.U i) =
            ∑ i : I, (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i) := by
          ext j
          simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin]
        have hs := Finset.sum_sdiff (Finset.subset_univ S_mix)
          (f := fun i => (trace (alg.V i * B) * alg.toCoefficients.gamma ξ₁ i) • (x'₁ ᵥ* alg.U i))
        rw [add_comm, ← hs, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
      rw [hvec_sum] at hex
      have hmix0 :
          (∑ k : Fin 3, (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k)) •
            (x'₁ ᵥ* alg.U (idx k))) = 0 := by
        have heq_u : ∀ k : Fin 3, x'₁ ᵥ* alg.U (idx k) = lam1 k • u₁ := fun k => by
          rw [hU_mix k, vecMul_add_ep, vecMul_vecMulVec_ep, vecMul_vecMulVec_ep,
            h10, h11, zero_smul, one_smul, zero_add]
        simp_rw [heq_u, smul_smul]
        rw [← Finset.sum_smul]
        have htr1 : (∑ k : Fin 3,
            (trace (alg.V (idx k) * B) * alg.toCoefficients.gamma ξ₁ (idx k) * lam1 k)) =
            trace (V'₁ * B) := by
          simp only [V'₁, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul_ep]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [htr1, hV1, Matrix.zero_mul, trace_zero, zero_smul]
      rw [hmix0, zero_add] at hex
      rw [hex]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hnot_idx : ∀ k, idx k ≠ i := fun k hk =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      by_cases hi1 : i ∈ I₁
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi1, rfl⟩)
      · have hγ1 : alg.toCoefficients.gamma ξ₁ i = 0 := by
          by_cases hiG : i ∈ G
          · by_cases hi0 : i ∈ I₀
            · exact (hI₀_pure i hi0).2
            · exact (hrest_hid i hiG hi0 hi1 hnot_idx).2
          · exact hξ₁_supp i hiG
        rw [hγ1, mul_zero, zero_smul]
        exact Submodule.zero_mem _
    have hdim3 : 3 ≤ finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) := by
      have hm := Submodule.finrank_mono htop
      simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hm
    have hdim2 : finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) ≤ 2 := by
      have hle : finrank K (Submodule.span K ((fun i => x'₁ ᵥ* alg.U i) '' I₁)) ≤
          ((fun i => x'₁ ᵥ* alg.U i) '' I₁).ncard := by
        simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
          (finrank_span_le_card (R := K) ((fun i => x'₁ ᵥ* alg.U i) '' I₁))
      exact (hle.trans Set.ncard_image_le).trans hI₁_card.le
    omega
  let μ₀ : Fin 3 → K := fun k => alg.toCoefficients.gamma ξ₀ (idx k)
  let μ₁ : Fin 3 → K := fun k => alg.toCoefficients.gamma ξ₁ (idx k)
  have hli_μ : LinearIndependent K ![μ₀, μ₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • μ₀ + c 1 • μ₁ = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hcomb : ∀ A B : Matrix (Fin 3) (Fin 3) K,
        c 0 * (trace (U'₀ * A) * trace (V'₀ * B)) +
        c 1 * (trace (U'₁ * A) * trace (V'₁ * B)) = 0 := fun A B => by
      rw [hpair0 A B, hpair1 A B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := congrFun hc' k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, μ₀, μ₁] at hk
      calc
        c 0 * (alg.toCoefficients.gamma ξ₀ (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B))) +
        c 1 * (alg.toCoefficients.gamma ξ₁ (idx k) * (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)))
            = (c 0 * alg.toCoefficients.gamma ξ₀ (idx k) + c 1 * alg.toCoefficients.gamma ξ₁ (idx k)) *
                (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := by ring
        _ = 0 := by rw [hk, zero_mul]
    obtain ⟨u'₀, hu'₀⟩ := exists_dotProduct_eq_one u₀ hu₀
    obtain ⟨u'₁, hu'₁⟩ := exists_dotProduct_eq_one u₁ hu₁
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hV0_ne
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hr₀
    obtain ⟨r₁, hr₁⟩ := Function.ne_iff.mp hV1_ne
    obtain ⟨c₁, hc₁⟩ := Function.ne_iff.mp hr₁
    have htr_single : ∀ (M : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3),
        trace (M * Matrix.single c r (1 : K)) = M r c := fun M r c => by
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
    have hc0_eq : c 0 = 0 := by
      have h := hcomb (vecMulVec u'₀ x'₀) (Matrix.single c₀ r₀ (1 : K))
      dsimp [U'₀, U'₁] at h
      rw [trace_vecMulVec_mul_vecMulVec_ep, trace_vecMulVec_mul_vecMulVec_ep,
        dotProduct_comm u₀ u'₀, h00, h01, hu'₀, htr_single V'₀ r₀ c₀] at h
      simp only [one_mul, zero_mul, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hc₀
    have hc1_eq : c 1 = 0 := by
      have h := hcomb (vecMulVec u'₁ x'₁) (Matrix.single c₁ r₁ (1 : K))
      dsimp [U'₀, U'₁] at h
      rw [trace_vecMulVec_mul_vecMulVec_ep, trace_vecMulVec_mul_vecMulVec_ep,
        dotProduct_comm u₁ u'₁, h10, h11, hu'₁, htr_single V'₁ r₁ c₁] at h
      simp only [one_mul, zero_mul, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hc₁
    intro i
    fin_cases i
    · exact hc0_eq
    · exact hc1_eq
  obtain ⟨k_star, M, hM0, hM1, hM2⟩ := exists_unit_matrix_with_standard_third_row μ₀ μ₁ hli_μ
  let U' : Fin 3 → Matrix (Fin 3) (Fin 3) K := ![U'₀, U'₁, alg.U (idx k_star)]
  let V' : Fin 3 → Matrix (Fin 3) (Fin 3) K := ![V'₀, V'₁, alg.V (idx k_star)]
  have hUF_vec : ∀ (x : Fin 3 → K) (hx : x ∈ F) (u : Fin 3 → K),
      (vecMulVec x u).transpose ∈ matricesInto (S := Fin 3) F := fun x hx u =>
    ⟨fun s => ⟨u s • x, Submodule.smul_mem F (u s) hx⟩, by
      ext s j
      change u s * x j = x j * u s
      exact mul_comm _ _⟩
  have hU'F : ∀ r : Fin 3, (U' r).transpose ∈ matricesInto (S := Fin 3) F := fun r => by
    fin_cases r
    · exact hUF_vec x₀ hx₀F u₀
    · exact hUF_vec x₁ hx₁F u₁
    · dsimp [U']
      rw [hU_mix k_star, Matrix.transpose_add]
      exact Submodule.add_mem _ (hUF_vec x₀ hx₀F _) (hUF_vec x₁ hx₁F _)
  have hpairs : ∀ (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3),
      trace (U' r * A) * trace (V' r * B) = ∑ k : Fin 3, (↑M : Matrix (Fin 3) (Fin 3) K) r k *
        (trace (alg.U (idx k) * A) * trace (alg.V (idx k) * B)) := fun A B r => by
    fin_cases r
    · simpa [U', V', hM0, μ₀] using hpair0 A B
    · simpa [U', V', hM1, μ₁] using hpair1 A B
    · dsimp [U', V']
      rw [Finset.sum_eq_single k_star
        (fun k _ hk => by rw [congrFun hM2 k]; simp [hk])
        (fun hm => False.elim (hm (Finset.mem_univ k_star)))]
      rw [congrFun hM2 k_star]
      simp
  let W'₂ : Matrix (Fin 3) (Fin 3) K :=
    ∑ k : Fin 3, (↑(M⁻¹) : Matrix (Fin 3) (Fin 3) K) k 2 • alg.W (idx k)
  have hW2_ξ0 : trace (W'₂ * ξ₀) = 0 := by
    simp only [W'₂, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul_ep]
    have hmul02 := congrFun (congrFun (Units.mul_inv M) 0) 2
    simp only [Matrix.mul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at hmul02
    rw [← hmul02]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk : (↑M : Matrix (Fin 3) (Fin 3) K) 0 k = trace (alg.W (idx k) * ξ₀) :=
      congrFun hM0 k
    rw [hmk, mul_comm]
  have hW2_ξ1 : trace (W'₂ * ξ₁) = 0 := by
    simp only [W'₂, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul_ep]
    have hmul12 := congrFun (congrFun (Units.mul_inv M) 1) 2
    simp only [Matrix.mul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)] at hmul12
    rw [← hmul12]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmk : (↑M : Matrix (Fin 3) (Fin 3) K) 1 k = trace (alg.W (idx k) * ξ₁) :=
      congrFun hM1 k
    rw [hmk, mul_comm]
  have hzero2 : ∀ C ∈ Submodule.span K ({ξ₀, ξ₁} : Set (Matrix (Fin 3) (Fin 3) K)),
      trace (W'₂ * C) = 0 := by
    intro C hC
    induction hC using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | hx1
      · exact hW2_ξ0
      · rw [Set.mem_singleton_iff.mp hx1]; exact hW2_ξ1
    | zero => simp
    | add x y _ _ ihx ihy => rw [Matrix.mul_add, trace_add, ihx, ihy, add_zero]
    | smul c x _ ihx => rw [Matrix.mul_smul, trace_smul, ihx, smul_zero]
  exact ⟨k_star, M, U', V', rfl, rfl, rfl, rfl, hV0_ne, hV1_ne, hU'F, hpairs, hzero2⟩

end Leaf2RankOneBasisChange

end MMRank.ExactAlgorithm
