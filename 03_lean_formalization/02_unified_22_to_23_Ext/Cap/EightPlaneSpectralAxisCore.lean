import MMRank.SupportedTestSpace
import MMRank.AlgorithmReflection
import MMRank.RankFactorization
import Cap.EightPlaneLeaf2RankOneBasis

set_option autoImplicit false


set_option autoImplicit false



namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section MatrixTwoRowDecomp

variable {K : Type*} [Field K]

/-- Every `3 × 3` matrix `U` whose columns lie in `F = span {x₀, x₁}` with dual covectors
    `x'ₜ ⬝ᵥ xₛ = δₜₛ` decomposes uniquely as `vecMulVec x₀ (x'₀ ᵥ* U) + vecMulVec x₁ (x'₁ ᵥ* U)`. -/
lemma matrix_eq_two_row_vecMulVec
    (F : Submodule K (Fin 3 → K))
    (x₀ x₁ x'₀ x'₁ : Fin 3 → K)
    (hF_span : F ≤ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (U : Matrix (Fin 3) (Fin 3) K)
    (hUF : U.transpose ∈ matricesInto (S := Fin 3) F) :
    U = vecMulVec x₀ (x'₀ ᵥ* U) + vecMulVec x₁ (x'₁ ᵥ* U) := by
  rcases hUF with ⟨cols, hcols⟩
  ext r c
  have hcol_c : (fun p => U p c) ∈ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)) := by
    have heq : (fun p => U p c) = (cols c : Fin 3 → K) := by
      ext p
      exact (congrFun (congrFun hcols c) p).symm
    rw [heq]
    exact hF_span (cols c).2
  rw [Submodule.mem_span_pair] at hcol_c
  rcases hcol_c with ⟨a, b, hab⟩
  have hUc : ∀ p, U p c = a * x₀ p + b * x₁ p := fun p => by
    have hp := congrFun hab p
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hp.symm
  have hx0c : (x'₀ ᵥ* U) c = a := by
    calc
      (x'₀ ᵥ* U) c = ∑ p : Fin 3, x'₀ p * (a * x₀ p + b * x₁ p) := by
        simp [Matrix.vecMul, dotProduct, hUc]
      _ = a * (x'₀ ⬝ᵥ x₀) + b * (x'₀ ⬝ᵥ x₁) := by
        simp only [dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => by ring)
      _ = a := by rw [h00, h01]; ring
  have hx1c : (x'₁ ᵥ* U) c = b := by
    calc
      (x'₁ ᵥ* U) c = ∑ p : Fin 3, x'₁ p * (a * x₀ p + b * x₁ p) := by
        simp [Matrix.vecMul, dotProduct, hUc]
      _ = a * (x'₁ ⬝ᵥ x₀) + b * (x'₁ ⬝ᵥ x₁) := by
        simp only [dotProduct, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => by ring)
      _ = b := by rw [h10, h11]; ring
  simp only [Matrix.add_apply, vecMulVec, Matrix.of_apply, hx0c, hx1c, hUc r]
  ring

/-- Over an infinite field `K`, given finitely many pairs `(a i, b i)` that never vanish
    simultaneously, there exists `c_reg ≠ 0` with `a i + c_reg * b i ≠ 0` for all `i`. -/
lemma exists_regular_pencil_scalar [Infinite K]
    {α : Type*} [Fintype α]
    (a b : α → K) (h_not_both0 : ∀ i : α, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ c_reg : K, c_reg ≠ 0 ∧ ∀ i : α, a i + c_reg * b i ≠ 0 := by
  let bad : Finset K :=
    insert 0 (Finset.univ.biUnion fun i : α => if b i = 0 then ∅ else {-a i * (b i)⁻¹})
  obtain ⟨c_reg, hc_not_mem⟩ := Infinite.exists_notMem_finset bad
  have hc_ne0 : c_reg ≠ 0 := fun h0 => hc_not_mem (by simp [bad, h0])
  refine ⟨c_reg, hc_ne0, fun i hz => ?_⟩
  by_cases hbi : b i = 0
  · rw [hbi, mul_zero, add_zero] at hz
    rcases h_not_both0 i with hai | hbi'
    · exact hai hz
    · exact hbi' hbi
  · apply hc_not_mem
    have hcb : c_reg * b i = -a i := eq_neg_of_add_eq_zero_right hz
    have hceq : c_reg = -a i * (b i)⁻¹ := by
      calc
        c_reg = (c_reg * b i) * (b i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hbi, mul_one]
        _ = -a i * (b i)⁻¹ := by rw [hcb]
    simp only [bad, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    right
    exact ⟨i, by simp [hbi, hceq]⟩

/-- Two `3 × 3` matrices agreeing on a dual-axis frame `{z₀, z₁, z_*}` (`fₛ ⬝ᵥ zₜ = δₛₜ`,
    `f₀ ⬝ᵥ z_* = f₁ ⬝ᵥ z_* = 0`, `z_* ≠ 0`) are equal over every `[Field K]`. -/
lemma eq_of_mulVec_dual_frame
    (f₀ f₁ z₀ z₁ z_star : Fin 3 → K)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hz_ne : z_star ≠ 0)
    (M₁ M₂ : Matrix (Fin 3) (Fin 3) K)
    (h0 : M₁ *ᵥ z₀ = M₂ *ᵥ z₀)
    (h1 : M₁ *ᵥ z₁ = M₂ *ᵥ z₁)
    (hz : M₁ *ᵥ z_star = M₂ *ᵥ z_star) :
    M₁ = M₂ := by
  have hli : LinearIndependent K ![z₀, z₁, z_star] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • z₀ + c 1 • z₁ + c 2 • z_star = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have hd := congrArg (fun v => f₀ ⬝ᵥ v) hc'
      simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
        hf00, hf01, hf0z, mul_one, mul_zero, add_zero] at hd
      exact hd
    have hc1 : c 1 = 0 := by
      have hd := congrArg (fun v => f₁ ⬝ᵥ v) hc'
      simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
        hf10, hf11, hf1z, mul_one, mul_zero, zero_add, add_zero] at hd
      exact hd
    rw [hc0, hc1, zero_smul, zero_smul, zero_add, zero_add] at hc'
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hc').resolve_right hz_ne
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let bZ : Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hall : ∀ v : Fin 3 → K, M₁ *ᵥ v = M₂ *ᵥ v := fun v => by
    rw [← bZ.sum_repr v]
    have hmap : ∀ (M : Matrix (Fin 3) (Fin 3) K),
        M *ᵥ (∑ k : Fin 3, bZ.repr v k • bZ k) =
        ∑ k : Fin 3, bZ.repr v k • (M *ᵥ bZ k) := fun M =>
      map_sum M.mulVecLin _ _ |>.trans (Finset.sum_congr rfl fun k _ =>
        M.mulVecLin.map_smul (bZ.repr v k) (bZ k))
    rw [hmap M₁, hmap M₂]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    fin_cases k
    · simpa [bZ] using h0
    · simpa [bZ] using h1
    · simpa [bZ] using hz
  ext r c
  have hcol := congrFun (hall (Pi.single c (1 : K))) r
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol

end MatrixTwoRowDecomp

section SecondLegSpectralDefect

variable {K I : Type*} [Field K] [Fintype I]

/-- Weighted second-leg evaluation along a common right-kernel axis `z_* : Fin 3 → K`:
    maps `y : Fin 3 → K` to `i ↦ γ(C, i) * (y ⬝ᵥ (V_i *ᵥ z_*))` on `R_vis`. -/
noncomputable def actualSecondLegAxisRead
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (R_vis : Set I) (C : Matrix (Fin 3) (Fin 3) K) (z_star : Fin 3 → K) :
    (Fin 3 → K) →ₗ[K] (R_vis → K) where
  toFun y i := alg.toCoefficients.gamma C i.1 * (y ⬝ᵥ (alg.V i.1 *ᵥ z_star))
  map_add' y₁ y₂ := by ext i; simp [add_dotProduct, mul_add]
  map_smul' c y := by ext i; simp [smul_dotProduct, smul_eq_mul, mul_left_comm]

/-- Nonzero test weights `γ(C, i) ≠ 0` preserve the exact physical second-leg axis span dimension
    `δ = finrank K (span {V_i *ᵥ z_* : i ∈ R_vis})`. -/
theorem actualSecondLegAxisRead_rank_eq_physical_span
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (R_vis : Set I) (C : Matrix (Fin 3) (Fin 3) K) (z_star : Fin 3 → K)
    (hc : ∀ i : R_vis, alg.toCoefficients.gamma C i.1 ≠ 0) :
    finrank K (actualSecondLegAxisRead alg R_vis C z_star).range =
      finrank K (Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star)) := by
  let M : Matrix R_vis (Fin 3) K :=
    fun i j => alg.toCoefficients.gamma C i.1 * (alg.V i.1 *ᵥ z_star) j
  have hmap : actualSecondLegAxisRead alg R_vis C z_star = M.mulVecLin := by
    apply LinearMap.ext
    intro y
    ext i
    change alg.toCoefficients.gamma C i.1 * (y ⬝ᵥ (alg.V i.1 *ᵥ z_star)) = (M *ᵥ y) i
    simp only [Matrix.mulVec, dotProduct, M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrow : ∀ i : R_vis, M.row i = alg.toCoefficients.gamma C i.1 • (alg.V i.1 *ᵥ z_star) :=
    fun i => by ext j; rfl
  have hspan :
      Submodule.span K (Set.range M.row) =
        Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [hrow i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hm := Submodule.smul_mem (Submodule.span K (Set.range M.row))
        (alg.toCoefficients.gamma C i.1)⁻¹ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hrow i, smul_smul, inv_mul_cancel₀ (hc i), one_smul] at hm
      exact hm
  rw [hmap, Matrix.finrank_range_mulVecLin, matrix_rank_eq_finrank_rowRange, range_vecMulLinear, hspan]

private lemma trace_mul_vecMulVec_sa
    (V : Matrix (Fin 3) (Fin 3) K) (z y : Fin 3 → K) :
    trace (V * vecMulVec z y) = y ⬝ᵥ (V *ᵥ z) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma vecMulVec_mul_vecMulVec_sa
    (x f z y : Fin 3 → K) :
    vecMulVec x f * vecMulVec z y = (f ⬝ᵥ z) • vecMulVec x y := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec, Matrix.of_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma vecMul_add_sa (x' : Fin 3 → K) (M₁ M₂ : Matrix (Fin 3) (Fin 3) K) :
    x' ᵥ* (M₁ + M₂) = x' ᵥ* M₁ + x' ᵥ* M₂ := by
  ext j
  simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]

private lemma vecMul_smul_sa (x' : Fin 3 → K) (c : K) (M : Matrix (Fin 3) (Fin 3) K) :
    x' ᵥ* (c • M) = c • (x' ᵥ* M) := by
  ext j
  simp only [Matrix.vecMul, Matrix.smul_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem regular_basis_operators_core
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G R_vis : Set I)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hvan_out : ∀ i ∈ G, i ∉ R_vis →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (c_reg : K) (hc_reg : c_reg ≠ 0)
    (hc : ∀ i : R_vis,
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0) :
    let C := vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁
    let T := vecMulVec x₁ f₁
    let d : R_vis → K := fun i => alg.toCoefficients.gamma T i.1 / alg.toCoefficients.gamma C i.1
    let E := actualSecondLegAxisRead alg R_vis C z_star
    ∃ (A : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K)
      (B : Matrix (Fin 3) (Fin 2) K →ₗ[K] (R_vis → K))
      (S₀ : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K),
      A.comp B = LinearMap.id ∧
      B.range ⊓ E.range = ⊥ ∧
      finrank K B.range = 6 ∧
      B.range ≤ S₀.ker ∧
      E.range ≤ S₀.ker ∧
      finrank K S₀.range + 6 +
        finrank K (Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star)) ≤
        R_vis.ncard ∧
      (∀ (i : R_vis) (j : Fin 3),
        (S₀ (Pi.single i (1 : K))) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j ∧
        (S₀ (Pi.single i (1 : K))) j 1 = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) ∧
      (∀ (X : Matrix (Fin 3) (Fin 2) K) (i : R_vis),
        B X i = alg.toCoefficients.gamma C i.1 *
          trace (alg.V i.1 * (vecMulVec z₀ (fun y => X y 0) + vecMulVec z₁ (fun y => X y 1)))) := by
  intro C T d E
  let A : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
    { toFun := fun w => Matrix.of fun j b =>
        if b = 0 then ∑ i : R_vis, w i * (x'₀ ᵥ* alg.U i.1) j
        else c_reg⁻¹ * ∑ i : R_vis, w i * (x'₁ ᵥ* alg.U i.1) j
      map_add' := fun w₁ w₂ => by
        ext j b
        by_cases hb : b = 0 <;> simp [hb, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r w => by
        ext j b
        by_cases hb : b = 0
        · simp [hb, Finset.mul_sum, mul_assoc]
        · simp only [Matrix.of_apply, hb, ↓reduceIte, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.smul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring }
  let B_in : Matrix (Fin 3) (Fin 2) K → Matrix (Fin 3) (Fin 3) K :=
    fun X => vecMulVec z₀ (fun y => X y 0) + vecMulVec z₁ (fun y => X y 1)
  let B : Matrix (Fin 3) (Fin 2) K →ₗ[K] (R_vis → K) :=
    { toFun := fun X i => alg.toCoefficients.gamma C i.1 * trace (alg.V i.1 * B_in X)
      map_add' := fun X₁ X₂ => by
        ext i
        have hBin : B_in (X₁ + X₂) = B_in X₁ + B_in X₂ := by
          ext r c; simp [B_in, vecMulVec, mul_add]; ring
        rw [hBin, Matrix.mul_add, trace_add, mul_add]
        rfl
      map_smul' := fun r X => by
        ext i
        have hBin : B_in (r • X) = r • B_in X := by
          ext p q; simp [B_in, vecMulVec, smul_eq_mul, mul_add, mul_left_comm]
        rw [hBin, Matrix.mul_smul, trace_smul]
        simp [smul_eq_mul, mul_left_comm] }
  let P : Matrix (Fin 3) (Fin 2) K →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
    { toFun := fun X => Matrix.of fun j b => if b = 0 then 0 else c_reg⁻¹ * X j 1
      map_add' := fun X₁ X₂ => by ext j b; by_cases hb : b = 0 <;> simp [hb, mul_add]
      map_smul' := fun r X => by
        ext j b
        by_cases hb : b = 0
        · simp [hb]
        · simp only [Matrix.of_apply, hb, ↓reduceIte, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
          ring }
  let diagD : (R_vis → K) →ₗ[K] (R_vis → K) :=
    { toFun := fun w i => d i * w i
      map_add' := fun w₁ w₂ => by ext i; simp [mul_add]
      map_smul' := fun r w => by ext i; simp [smul_eq_mul, mul_left_comm] }
  let S₀ : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K :=
    A.comp diagD - P.comp A
  have hC_supp : C ∈ alg.toCoefficients.supportedTests G :=
    Submodule.add_mem _ hξ₀ (Submodule.smul_mem _ c_reg hξ₁)
  have hC_out_R : ∀ i ∉ R_vis, alg.toCoefficients.gamma C i = 0 := fun i hiR => by
    by_cases hiG : i ∈ G
    · have ⟨h0, h1⟩ := hvan_out i hiG hiR
      change alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i = 0
      rw [map_add, map_smul]
      simp [h0, h1]
    · exact (Coefficients.mem_supportedTests _ _ _).mp hC_supp i hiG
  have hT_out_R : ∀ i ∉ R_vis, alg.toCoefficients.gamma T i = 0 := fun i hiR => by
    by_cases hiG : i ∈ G
    · exact (hvan_out i hiG hiR).2
    · exact (Coefficients.mem_supportedTests _ _ _).mp hξ₁ i hiG
  have hread : ∀ (Z : Matrix (Fin 3) (Fin 3) K),
      (∀ i ∉ R_vis, alg.toCoefficients.gamma Z i = 0) →
      ∀ (M_B : Matrix (Fin 3) (Fin 3) K),
        Z * M_B = ∑ i : R_vis, (alg.toCoefficients.gamma Z i.1 * trace (alg.V i.1 * M_B)) • alg.U i.1 := by
    intro Z hZ M_B
    have he := alg.rotate.exact_formula M_B Z
    change Z * M_B = ∑ i : I, (trace (alg.V i * M_B) * alg.toCoefficients.gamma Z i) • alg.U i at he
    rw [he]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ R_vis)]
    have hnot0 : (∑ i ∈ Finset.univ.filter (fun i : I => ¬ i ∈ R_vis),
        (trace (alg.V i * M_B) * alg.toCoefficients.gamma Z i) • alg.U i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hZ i (Finset.mem_filter.mp hi).2, mul_zero, zero_smul]
    rw [hnot0, add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter (fun i : I => i ∈ R_vis))
      (fun _ => by simp)
      (fun i => (alg.toCoefficients.gamma Z i * trace (alg.V i * M_B)) • alg.U i)).symm.trans
      (Finset.sum_congr rfl fun i _ => by rw [mul_comm]) |> Eq.symm
  have hA_from_sum : ∀ (w : R_vis → K) (M_sum : Matrix (Fin 3) (Fin 3) K),
      M_sum = (∑ i : R_vis, w i • alg.U i.1) →
      ∀ j : Fin 3,
        (A w) j 0 = (x'₀ ᵥ* M_sum) j ∧
        (A w) j 1 = c_reg⁻¹ * (x'₁ ᵥ* M_sum) j := by
    intro w M_sum hM j
    subst hM
    constructor
    · simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ↓reduceIte,
        Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, hne10, ↓reduceIte]
      congr 1
      simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hvecMul_vMV : ∀ (x' x y : Fin 3 → K), x' ᵥ* vecMulVec x y = (x' ⬝ᵥ x) • y := fun x' x y => by
    ext j
    simp only [Matrix.vecMul, vecMulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hd_cancel : ∀ (i : R_vis) (t : K),
      d i * (alg.toCoefficients.gamma C i.1 * t) = alg.toCoefficients.gamma T i.1 * t := by
    intro i t
    dsimp [d]
    calc
      (alg.toCoefficients.gamma T i.1 / alg.toCoefficients.gamma C i.1) *
          (alg.toCoefficients.gamma C i.1 * t)
        = alg.toCoefficients.gamma T i.1 *
            ((alg.toCoefficients.gamma C i.1)⁻¹ * alg.toCoefficients.gamma C i.1) * t := by
          rw [div_eq_mul_inv]; ring
      _ = alg.toCoefficients.gamma T i.1 * t := by
          rw [inv_mul_cancel₀ (hc i), mul_one]
  have hAB : A.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro X
    have hCB := hread C hC_out_R (B_in X)
    have hCB_eval : C * B_in X =
        vecMulVec x₀ (fun y => X y 0) + c_reg • vecMulVec x₁ (fun y => X y 1) := by
      dsimp [C, B_in]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
        vecMulVec_mul_vecMulVec_sa, vecMulVec_mul_vecMulVec_sa,
        vecMulVec_mul_vecMulVec_sa, vecMulVec_mul_vecMulVec_sa,
        hf00, hf01, hf10, hf11]
      simp
    ext j b
    have ⟨hcol0, hcol1⟩ := hA_from_sum (B X) (C * B_in X) hCB j
    fin_cases b
    · change (A (B X)) j 0 = X j 0
      rw [hcol0, hCB_eval, vecMul_add_sa, vecMul_smul_sa, hvecMul_vMV, hvecMul_vMV,
        h00, h01, one_smul, zero_smul, smul_zero, add_zero]
    · change (A (B X)) j 1 = X j 1
      rw [hcol1, hCB_eval, vecMul_add_sa, vecMul_smul_sa, hvecMul_vMV, hvecMul_vMV,
        h10, h11, zero_smul, one_smul, zero_add]
      simp [inv_mul_cancel_left₀ hc_reg]
  have hAdB : A.comp (diagD.comp B) = P := by
    apply LinearMap.ext
    intro X
    have hTB := hread T hT_out_R (B_in X)
    have hTB_w : diagD (B X) = fun i : R_vis =>
        alg.toCoefficients.gamma T i.1 * trace (alg.V i.1 * B_in X) := by
      ext i
      exact hd_cancel i (trace (alg.V i.1 * B_in X))
    have hTB_eval : T * B_in X = vecMulVec x₁ (fun y => X y 1) := by
      dsimp [T, B_in]
      rw [Matrix.mul_add, vecMulVec_mul_vecMulVec_sa, vecMulVec_mul_vecMulVec_sa, hf10, hf11]
      simp
    ext j b
    have ⟨hcol0, hcol1⟩ := hA_from_sum (diagD (B X)) (T * B_in X) (by rw [hTB_w]; exact hTB) j
    fin_cases b
    · change (A (diagD (B X))) j 0 = (P X) j 0
      rw [hcol0, hTB_eval]
      have h1 := congrFun (hvecMul_vMV x'₀ x₁ (fun y => X y 1)) j
      rw [h01, zero_smul] at h1
      simpa [P] using h1
    · change (A (diagD (B X))) j 1 = (P X) j 1
      rw [hcol1, hTB_eval]
      have h1 := congrFun (hvecMul_vMV x'₁ x₁ (fun y => X y 1)) j
      rw [h11, one_smul] at h1
      simpa [P] using congrArg (fun t => c_reg⁻¹ * t) h1
  have hAE : A.comp E = 0 := by
    apply LinearMap.ext
    intro y
    have hCE := hread C hC_out_R (vecMulVec z_star y)
    have hEw : E y = fun i : R_vis =>
        alg.toCoefficients.gamma C i.1 * trace (alg.V i.1 * vecMulVec z_star y) := by
      ext i; simp [E, actualSecondLegAxisRead, trace_mul_vecMulVec_sa]
    have hCE0 : C * vecMulVec z_star y = 0 := by
      dsimp [C]
      rw [Matrix.add_mul, Matrix.smul_mul, vecMulVec_mul_vecMulVec_sa,
        vecMulVec_mul_vecMulVec_sa, hf0z, hf1z]
      simp
    ext j b
    have ⟨hcol0, hcol1⟩ := hA_from_sum (E y) (C * vecMulVec z_star y) (by rw [hEw]; exact hCE) j
    fin_cases b
    · change (A (E y)) j 0 = 0
      rw [hcol0, hCE0]; simp
    · change (A (E y)) j 1 = 0
      rw [hcol1, hCE0]; simp
  have hAdE : A.comp (diagD.comp E) = 0 := by
    apply LinearMap.ext
    intro y
    have hTE := hread T hT_out_R (vecMulVec z_star y)
    have hTE_w : diagD (E y) = fun i : R_vis =>
        alg.toCoefficients.gamma T i.1 * trace (alg.V i.1 * vecMulVec z_star y) := by
      ext i
      change d i * (alg.toCoefficients.gamma C i.1 * (y ⬝ᵥ (alg.V i.1 *ᵥ z_star))) = _
      rw [← trace_mul_vecMulVec_sa]
      exact hd_cancel i (trace (alg.V i.1 * vecMulVec z_star y))
    have hTE0 : T * vecMulVec z_star y = 0 := by
      dsimp [T]
      rw [vecMulVec_mul_vecMulVec_sa, hf1z, zero_smul]
    ext j b
    have ⟨hcol0, hcol1⟩ := hA_from_sum (diagD (E y)) (T * vecMulVec z_star y)
      (by rw [hTE_w]; exact hTE) j
    fin_cases b
    · change (A (diagD (E y))) j 0 = 0
      rw [hcol0, hTE0]; simp
    · change (A (diagD (E y))) j 1 = 0
      rw [hcol1, hTE0]; simp
  have hABx : ∀ X, A (B X) = X := fun X => DFunLike.congr_fun hAB X
  have hAdBx : ∀ X, A (diagD (B X)) = P X := fun X => DFunLike.congr_fun hAdB X
  have hAEx : ∀ y, A (E y) = 0 := fun y => DFunLike.congr_fun hAE y
  have hAdEx : ∀ y, A (diagD (E y)) = 0 := fun y => DFunLike.congr_fun hAdE y
  have hBker : B.range ≤ S₀.ker := by
    rintro _ ⟨X, rfl⟩
    change A (diagD (B X)) - P (A (B X)) = 0
    rw [hAdBx, hABx, sub_self]
  have hEker : E.range ≤ S₀.ker := by
    rintro _ ⟨y, rfl⟩
    change A (diagD (E y)) - P (A (E y)) = 0
    rw [hAdEx, hAEx, map_zero, sub_zero]
  have hdisj : B.range ⊓ E.range = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨X, rfl⟩, ⟨y, hy⟩⟩
    have hX0 : X = 0 := by
      calc
        X = A (B X) := (hABx X).symm
        _ = A (E y) := congrArg A hy.symm
        _ = 0 := hAEx y
    rw [Submodule.mem_bot, hX0, map_zero]
  have hBinj : Function.Injective B := fun X₁ X₂ h => by
    simpa [hABx] using congrArg A h
  have hB6 : finrank K B.range = 6 := by
    rw [LinearMap.finrank_range_of_inj hBinj, Module.finrank_matrix,
      Fintype.card_fin, Fintype.card_fin, finrank_self, mul_one]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq B.range E.range
  rw [hdisj, finrank_bot, add_zero, hB6] at hsup
  have hmono := Submodule.finrank_mono (sup_le hBker hEker)
  have hrk := S₀.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at hrk
  have hErk : finrank K E.range =
      finrank K (Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star)) :=
    actualSecondLegAxisRead_rank_eq_physical_span alg R_vis C z_star hc
  have hbound :
      finrank K S₀.range + 6 +
        finrank K (Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star)) ≤
        R_vis.ncard := by
    omega
  refine ⟨A, B, S₀, hAB, hdisj, hB6, hBker, hEker, hbound, fun i j => ?_, fun _ _ => rfl⟩
  constructor
  · change (A (diagD (Pi.single i 1)) - P (A (Pi.single i 1))) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j
    simp only [Matrix.sub_apply, A, diagD, P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      ↓reduceIte, sub_zero]
    rw [Finset.sum_eq_single i
      (fun k _ hki => by simp [hki])
      (fun hm => False.elim (hm (Finset.mem_univ i)))]
    simp
  · change (A (diagD (Pi.single i 1)) - P (A (Pi.single i 1))) j 1 =
      ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j
    have hne10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.sub_apply, A, diagD, P, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      hne10, ↓reduceIte]
    rw [Finset.sum_eq_single i
      (fun k _ hki => by simp [hki])
      (fun hm => False.elim (hm (Finset.mem_univ i))),
      Finset.sum_eq_single i
      (fun k _ hki => by simp [hki])
      (fun hm => False.elim (hm (Finset.mem_univ i)))]
    simp only [Pi.single_eq_same, mul_one, one_mul]
    ring

/-- **Explicit Regular Rank-1 Basis Spectral Defect Theorem (`eight_plane_cross_overlap.md` §2)**:
    For `ξ₀ = x₀ ⊗ f₀, ξ₁ = x₁ ⊗ f₁ ∈ supportedTests G` and `C = ξ₀ + c_reg • ξ₁` nonvanishing on
    `R_vis ⊆ G`, constructs `(A, B, E, P, S₀)` on `(R_vis → K)` proving
    `finrank K S₀.range + 6 + δ ≤ R_vis.ncard` AND the exact per-coordinate action of `S₀`. -/
theorem regular_basis_second_leg_spectral_defect
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K))
    (G R_vis : Set I) (_hR_sub : R_vis ⊆ G)
    (_hGF : ∀ i ∈ R_vis, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K)
    (_hF_span : F ≤ Submodule.span K ({x₀, x₁} : Set (Fin 3 → K)))
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hvan_out : ∀ i ∈ G, i ∉ R_vis →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (c_reg : K) (hc_reg : c_reg ≠ 0)
    (hc : ∀ i : R_vis,
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0) :
    let C := vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁
    let T := vecMulVec x₁ f₁
    let d : R_vis → K := fun i => alg.toCoefficients.gamma T i.1 / alg.toCoefficients.gamma C i.1
    let E := actualSecondLegAxisRead alg R_vis C z_star
    ∃ (A : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K)
      (B : Matrix (Fin 3) (Fin 2) K →ₗ[K] (R_vis → K))
      (S₀ : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K),
      A.comp B = LinearMap.id ∧
      B.range ⊓ E.range = ⊥ ∧
      finrank K B.range = 6 ∧
      B.range ≤ S₀.ker ∧
      E.range ≤ S₀.ker ∧
      finrank K S₀.range + 6 +
        finrank K (Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star)) ≤
        R_vis.ncard ∧
      (∀ (i : R_vis) (j : Fin 3),
        (S₀ (Pi.single i (1 : K))) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j ∧
        (S₀ (Pi.single i (1 : K))) j 1 = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) := by
  intro C T d E
  obtain ⟨A, B, S₀, hAB, hdisj, hB6, hBker, hEker, hbound, hcoord, _⟩ :=
    regular_basis_operators_core alg G R_vis x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star
      h00 h01 h10 h11 hf00 hf01 hf10 hf11 hf0z hf1z hξ₀ hξ₁ hvan_out c_reg hc_reg hc
  exact ⟨A, B, S₀, hAB, hdisj, hB6, hBker, hEker, hbound, hcoord⟩

/-- **Kernel Dual-Frame Extraction (`m ≠ 1` and `m = 2 ⟹ V_{i₂} = c • V_{i₁}` over arbitrary `[Field K]`)**:
    Under the regular rank-`1` basis setup (`B.range ≤ S₀.ker`, `E.range ≤ S₀.ker` with weight `γ(C, i) ≠ 0`):
    1. No single visible label `i_star : R_vis` with `alg.V i_star.1 ≠ 0` can be the sole non-kernel coordinate
       of `S₀` (`m = 1` is impossible!).
    2. Whenever `S₀` vanishes on all `Pi.single i 1` except two distinct coordinates `i₁ ≠ i₂` satisfying
       `S₀ (Pi.single i₂ 1) = (-r) • S₀ (Pi.single i₁ 1)` (`r ≠ 0`, `S₀ (Pi.single i₁ 1) ≠ 0`),
       their second-leg matrices are strictly proportional: `alg.V i₂.1 = c • alg.V i₁.1` with `c ≠ 0`! -/
theorem regular_basis_m1_excluded_and_m2_same_V
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (G R_vis : Set I)
    (x₀ x₁ f₀ f₁ z₀ z₁ z_star : Fin 3 → K)
    (hf00 : f₀ ⬝ᵥ z₀ = 1) (hf01 : f₀ ⬝ᵥ z₁ = 0)
    (hf10 : f₁ ⬝ᵥ z₀ = 0) (hf11 : f₁ ⬝ᵥ z₁ = 1)
    (hf0z : f₀ ⬝ᵥ z_star = 0) (hf1z : f₁ ⬝ᵥ z_star = 0)
    (hz_ne : z_star ≠ 0)
    (hξ₀ : vecMulVec x₀ f₀ ∈ alg.toCoefficients.supportedTests G)
    (hξ₁ : vecMulVec x₁ f₁ ∈ alg.toCoefficients.supportedTests G)
    (hvan_out : ∀ i ∈ G, i ∉ R_vis →
      alg.toCoefficients.gamma (vecMulVec x₀ f₀) i = 0 ∧
      alg.toCoefficients.gamma (vecMulVec x₁ f₁) i = 0)
    (c_reg : K) (hc_reg : c_reg ≠ 0)
    (hc : ∀ i : R_vis,
      alg.toCoefficients.gamma (vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁) i.1 ≠ 0)
    (x'₀ x'₁ : Fin 3 → K)
    (h00 : x'₀ ⬝ᵥ x₀ = 1) (h01 : x'₀ ⬝ᵥ x₁ = 0)
    (h10 : x'₁ ⬝ᵥ x₀ = 0) (h11 : x'₁ ⬝ᵥ x₁ = 1) :
    let C := vecMulVec x₀ f₀ + c_reg • vecMulVec x₁ f₁
    let T := vecMulVec x₁ f₁
    let d : R_vis → K := fun i => alg.toCoefficients.gamma T i.1 / alg.toCoefficients.gamma C i.1
    ∃ (S₀ : (R_vis → K) →ₗ[K] Matrix (Fin 3) (Fin 2) K),
      finrank K S₀.range + 6 +
        finrank K (Submodule.span K (Set.range fun i : R_vis => alg.V i.1 *ᵥ z_star)) ≤
        R_vis.ncard ∧
      (∀ (i : R_vis) (j : Fin 3),
        (S₀ (Pi.single i (1 : K))) j 0 = d i * (x'₀ ᵥ* alg.U i.1) j ∧
        (S₀ (Pi.single i (1 : K))) j 1 = ((d i - c_reg⁻¹) * c_reg⁻¹) * (x'₁ ᵥ* alg.U i.1) j) ∧
      (∀ i_star : R_vis, alg.V i_star.1 ≠ 0 → S₀ (Pi.single i_star (1 : K)) ≠ 0 →
        (∀ i : R_vis, i ≠ i_star → S₀ (Pi.single i (1 : K)) = 0) → False) ∧
      (∀ (i₁ i₂ : R_vis) (r : K), i₁ ≠ i₂ → r ≠ 0 →
        S₀ (Pi.single i₁ (1 : K)) ≠ 0 →
        S₀ (Pi.single i₂ (1 : K)) = (-r) • S₀ (Pi.single i₁ (1 : K)) →
        (∀ i : R_vis, i ≠ i₁ → i ≠ i₂ → S₀ (Pi.single i (1 : K)) = 0) →
        ∃ c : K, c ≠ 0 ∧ alg.V i₂.1 = c • alg.V i₁.1) := by
  intro C T d
  let E := actualSecondLegAxisRead alg R_vis C z_star
  obtain ⟨_, B, S₀, _, _, _, hBker, hEker, hbound, hcoord, hB_apply⟩ :=
    regular_basis_operators_core alg G R_vis x₀ x₁ x'₀ x'₁ f₀ f₁ z₀ z₁ z_star
      h00 h01 h10 h11 hf00 hf01 hf10 hf11 hf0z hf1z hξ₀ hξ₁ hvan_out c_reg hc_reg hc
  have hBS0 : ∀ X, S₀ (B X) = 0 := fun X => hBker ⟨X, rfl⟩
  have hES0 : ∀ y, S₀ (E y) = 0 := fun y => hEker ⟨y, rfl⟩
  have hS0_sum : ∀ w : R_vis → K, S₀ w = ∑ i : R_vis, w i • S₀ (Pi.single i (1 : K)) := fun w => by
    have hw : w = ∑ i : R_vis, w i • Pi.single i (1 : K) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => S₀.map_smul (w i) (Pi.single i (1 : K))
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨S₀, hbound, hcoord, ?_, ?_⟩
  · -- Part 1: `m = 1` excluded (`alg.V i_star.1 = 0`, contradiction):
    intro i_star hV_ne hS_ne hother0
    have hw_zero : ∀ w : R_vis → K, S₀ w = 0 → w i_star = 0 := fun w hw0 => by
      rw [hS0_sum w, Finset.sum_eq_single i_star
        (fun i _ hi => by rw [hother0 i hi, smul_zero])
        (fun hm => False.elim (hm (Finset.mem_univ i_star)))] at hw0
      exact (smul_eq_zero.mp hw0).resolve_right hS_ne
    have hz0_eq : alg.V i_star.1 *ᵥ z₀ = 0 := by
      ext j
      let X0 : Matrix (Fin 3) (Fin 2) K :=
        Matrix.of fun p b => if b = 0 then (Pi.single j (1 : K) : Fin 3 → K) p else 0
      have hb0 := hw_zero (B X0) (hBS0 X0)
      rw [hB_apply X0 i_star] at hb0
      have hBin0 : (vecMulVec z₀ (fun y => X0 y 0) + vecMulVec z₁ (fun y => X0 y 1)) =
          vecMulVec z₀ (Pi.single j (1 : K)) := by
        ext p q; simp [X0, h10_ne, vecMulVec]
      rw [hBin0, trace_mul_vecMulVec_sa] at hb0
      have hdot0 : Pi.single j (1 : K) ⬝ᵥ (alg.V i_star.1 *ᵥ z₀) = 0 :=
        (mul_eq_zero.mp hb0).resolve_left (hc i_star)
      simpa [dotProduct, Pi.single_apply] using hdot0
    have hz1_eq : alg.V i_star.1 *ᵥ z₁ = 0 := by
      ext j
      let X1 : Matrix (Fin 3) (Fin 2) K :=
        Matrix.of fun p b => if b = 0 then 0 else (Pi.single j (1 : K) : Fin 3 → K) p
      have hb1 := hw_zero (B X1) (hBS0 X1)
      rw [hB_apply X1 i_star] at hb1
      have hBin1 : (vecMulVec z₀ (fun y => X1 y 0) + vecMulVec z₁ (fun y => X1 y 1)) =
          vecMulVec z₁ (Pi.single j (1 : K)) := by
        ext p q; simp [X1, h10_ne, vecMulVec]
      rw [hBin1, trace_mul_vecMulVec_sa] at hb1
      have hdot1 : Pi.single j (1 : K) ⬝ᵥ (alg.V i_star.1 *ᵥ z₁) = 0 :=
        (mul_eq_zero.mp hb1).resolve_left (hc i_star)
      simpa [dotProduct, Pi.single_apply] using hdot1
    have hzs_eq : alg.V i_star.1 *ᵥ z_star = 0 := by
      ext j
      have he := hw_zero (E (Pi.single j (1 : K))) (hES0 (Pi.single j (1 : K)))
      change alg.toCoefficients.gamma C i_star.1 *
        (Pi.single j (1 : K) ⬝ᵥ (alg.V i_star.1 *ᵥ z_star)) = 0 at he
      have hdots : Pi.single j (1 : K) ⬝ᵥ (alg.V i_star.1 *ᵥ z_star) = 0 :=
        (mul_eq_zero.mp he).resolve_left (hc i_star)
      simpa [dotProduct, Pi.single_apply] using hdots
    apply hV_ne
    exact eq_of_mulVec_dual_frame f₀ f₁ z₀ z₁ z_star hf00 hf01 hf10 hf11 hf0z hf1z hz_ne
      (alg.V i_star.1) 0
      (by simpa using hz0_eq) (by simpa using hz1_eq) (by simpa using hzs_eq)
  · -- Part 2: `m = 2` forces `alg.V i₂.1 = c • alg.V i₁.1` with `c ≠ 0`:
    intro i₁ i₂ r hne hr_ne hS1_ne hS2_eq hother0
    have hw_rel : ∀ w : R_vis → K, S₀ w = 0 → w i₁ = r * w i₂ := fun w hw0 => by
      rw [hS0_sum w] at hw0
      have hsplit2 : (∑ i : R_vis, w i • S₀ (Pi.single i (1 : K))) =
          w i₁ • S₀ (Pi.single i₁ (1 : K)) + w i₂ • S₀ (Pi.single i₂ (1 : K)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
        have hrest : (∑ i ∈ (Finset.univ.erase i₁).erase i₂, w i • S₀ (Pi.single i (1 : K))) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
            have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            rw [hother0 i hi1 hi2, smul_zero]
        rw [hrest, add_zero]
      rw [hsplit2, hS2_eq, smul_smul, ← add_smul] at hw0
      have hsc : w i₁ + w i₂ * (-r) = 0 := (smul_eq_zero.mp hw0).resolve_right hS1_ne
      have hneg := eq_neg_of_add_eq_zero_left hsc
      calc
        w i₁ = -(w i₂ * (-r)) := hneg
        _ = r * w i₂ := by ring
    let c : K := alg.toCoefficients.gamma C i₁.1 * (r * alg.toCoefficients.gamma C i₂.1)⁻¹
    have hdenom_ne : r * alg.toCoefficients.gamma C i₂.1 ≠ 0 := mul_ne_zero hr_ne (hc i₂)
    have hc_ne : c ≠ 0 := mul_ne_zero (hc i₁) (inv_ne_zero hdenom_ne)
    have hscale : ∀ a₁ a₂ : K,
        alg.toCoefficients.gamma C i₁.1 * a₁ = r * (alg.toCoefficients.gamma C i₂.1 * a₂) →
        a₂ = c * a₁ := fun a₁ a₂ hrel => by
      calc
        a₂ = ((r * alg.toCoefficients.gamma C i₂.1)⁻¹ *
            (r * alg.toCoefficients.gamma C i₂.1)) * a₂ := by
          rw [inv_mul_cancel₀ hdenom_ne, one_mul]
        _ = (r * alg.toCoefficients.gamma C i₂.1)⁻¹ *
            (r * (alg.toCoefficients.gamma C i₂.1 * a₂)) := by ring
        _ = (r * alg.toCoefficients.gamma C i₂.1)⁻¹ * (alg.toCoefficients.gamma C i₁.1 * a₁) := by
          rw [← hrel]
        _ = c * a₁ := by dsimp [c]; ring
    have hz0_eq : alg.V i₂.1 *ᵥ z₀ = (c • alg.V i₁.1) *ᵥ z₀ := by
      ext j
      let X0 : Matrix (Fin 3) (Fin 2) K :=
        Matrix.of fun p b => if b = 0 then (Pi.single j (1 : K) : Fin 3 → K) p else 0
      have hBin0 : (vecMulVec z₀ (fun y => X0 y 0) + vecMulVec z₁ (fun y => X0 y 1)) =
          vecMulVec z₀ (Pi.single j (1 : K)) := by
        ext p q; simp [X0, h10_ne, vecMulVec]
      have hb0 := hw_rel (B X0) (hBS0 X0)
      rw [hB_apply X0 i₁, hB_apply X0 i₂, hBin0, trace_mul_vecMulVec_sa,
        trace_mul_vecMulVec_sa] at hb0
      have hj := hscale _ _ hb0
      simpa [dotProduct, Pi.single_apply, Matrix.smul_mulVec] using hj
    have hz1_eq : alg.V i₂.1 *ᵥ z₁ = (c • alg.V i₁.1) *ᵥ z₁ := by
      ext j
      let X1 : Matrix (Fin 3) (Fin 2) K :=
        Matrix.of fun p b => if b = 0 then 0 else (Pi.single j (1 : K) : Fin 3 → K) p
      have hBin1 : (vecMulVec z₀ (fun y => X1 y 0) + vecMulVec z₁ (fun y => X1 y 1)) =
          vecMulVec z₁ (Pi.single j (1 : K)) := by
        ext p q; simp [X1, h10_ne, vecMulVec]
      have hb1 := hw_rel (B X1) (hBS0 X1)
      rw [hB_apply X1 i₁, hB_apply X1 i₂, hBin1, trace_mul_vecMulVec_sa,
        trace_mul_vecMulVec_sa] at hb1
      have hj := hscale _ _ hb1
      simpa [dotProduct, Pi.single_apply, Matrix.smul_mulVec] using hj
    have hzs_eq : alg.V i₂.1 *ᵥ z_star = (c • alg.V i₁.1) *ᵥ z_star := by
      ext j
      have he := hw_rel (E (Pi.single j (1 : K))) (hES0 (Pi.single j (1 : K)))
      change alg.toCoefficients.gamma C i₁.1 *
          (Pi.single j (1 : K) ⬝ᵥ (alg.V i₁.1 *ᵥ z_star)) =
        r * (alg.toCoefficients.gamma C i₂.1 *
          (Pi.single j (1 : K) ⬝ᵥ (alg.V i₂.1 *ᵥ z_star))) at he
      have hj := hscale _ _ he
      simpa [dotProduct, Pi.single_apply, Matrix.smul_mulVec] using hj
    exact ⟨c, hc_ne, eq_of_mulVec_dual_frame f₀ f₁ z₀ z₁ z_star hf00 hf01 hf10 hf11 hf0z hf1z hz_ne
      (alg.V i₂.1) (c • alg.V i₁.1) hz0_eq hz1_eq hzs_eq⟩

end SecondLegSpectralDefect

end MMRank.ExactAlgorithm
