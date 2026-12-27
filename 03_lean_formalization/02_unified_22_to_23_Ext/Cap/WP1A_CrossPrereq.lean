import MMRank.TraceDuality
import MMRank.LengthTwentyOne
import MMRank.AlgorithmReflection
import MMRank.PointClassBudget
import MMRank.NormalizedHyperplane
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric

set_option autoImplicit false




set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

section CrossCapacitySymmetry

variable {K : Type*} [Field K]

/-- `Mat₂(K) ⊗ I₂` embedded into `4 × 4` (`Fin 2 × Fin 2`) matrices. -/
def crossBlockMat (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  fun x y => if x.2 = y.2 then M x.1 y.1 else 0

/-- Arbitrary-`[Field K]` (`char K = 2` included!) obstruction in `cross_capacity.md` §3 L112
    (`DEC13_P0_GEOMETRY_CAPACITY_AUDIT.md` L80):
    if `H : Mat₄(K)` satisfies `(crossBlockMat M) * H = H * (crossBlockMat M)ᵀ` for all
    `M : Mat₂(K)` (even without needing `H.IsSymm`), then `H = 0`. -/
theorem cross_capacity_symmetry_obstruction
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)
    (hcomm : ∀ M : Matrix (Fin 2) (Fin 2) K,
      crossBlockMat M * H = H * (crossBlockMat M).transpose) :
    H = 0 := by
  have heq_mul (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 × Fin 2) :
      (∑ z : Fin 2 × Fin 2, crossBlockMat M x z * H z y) =
        ∑ z : Fin 2 × Fin 2, H x z * crossBlockMat M y z := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun (hcomm M) x) y
  have h11 (i j : Fin 2) : H (1, i) (1, j) = 0 := by
    have h := heq_mul (Matrix.single 0 1 1) (0, i) (1, j)
    simp [crossBlockMat, Matrix.single_apply, Fintype.sum_prod_type] at h
    exact h
  have h00 (i j : Fin 2) : H (0, i) (0, j) = 0 := by
    have h := heq_mul (Matrix.single 1 0 1) (1, i) (0, j)
    simp [crossBlockMat, Matrix.single_apply, Fintype.sum_prod_type] at h
    exact h
  have h01 (i j : Fin 2) : H (0, i) (1, j) = 0 := by
    have h := heq_mul (Matrix.single 0 0 1) (0, i) (1, j)
    simp [crossBlockMat, Matrix.single_apply, Fintype.sum_prod_type] at h
    exact h
  have h10 (i j : Fin 2) : H (1, i) (0, j) = 0 := by
    have h := heq_mul (Matrix.single 1 1 1) (1, i) (0, j)
    simp [crossBlockMat, Matrix.single_apply, Fintype.sum_prod_type] at h
    exact h
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  · exact h00 i j
  · exact h01 i j
  · exact h10 i j
  · exact h11 i j

theorem cross_capacity_invertible_H_impossible
    (H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)
    (hinv : IsUnit H)
    (hcomm : ∀ M : Matrix (Fin 2) (Fin 2) K,
      crossBlockMat M * H = H * (crossBlockMat M).transpose) :
    False := by
  have h0 : H = 0 := cross_capacity_symmetry_obstruction H hcomm
  rw [h0] at hinv
  obtain ⟨u, hu⟩ := hinv
  have h1 : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) = 0 := by
    calc (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)
        = u.val * u.inv := u.val_inv.symm
      _ = 0 * u.inv := by rw [hu]
      _ = 0 := Matrix.zero_mul _
  have hcell := congrFun (congrFun h1 (0, 0)) (0, 0)
  simp at hcell

end CrossCapacitySymmetry

section CrossCapacityFactorsW55
variable {K : Type*} [Field K]

/-- Arbitrary-`[Field K]` (`char K = 2` included!) bridge to `cross_capacity.md` §3 L112:
    if invertible `4 × 4` matrices `U, V` make `U * crossBlockMat M * V` symmetric for all
    `M : Mat₂(K)`, then `False` (via `W54`'s `cross_capacity_invertible_H_impossible`). -/
theorem cross_capacity_symmetric_factor_impossible
    (U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)
    (hU : IsUnit U) (hV : IsUnit V)
    (hsym : ∀ M : Matrix (Fin 2) (Fin 2) K, (U * crossBlockMat M * V).IsSymm) :
    False := by
  let u := hU.unit
  have hu_val : u.val = U := rfl
  have hcb1 : crossBlockMat (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [crossBlockMat]
  have h1 := hsym 1
  rw [Matrix.IsSymm, hcb1, Matrix.mul_one, Matrix.transpose_mul] at h1
  have hUV : u.inv * V.transpose = V * u.inv.transpose := by
    calc
      u.inv * V.transpose
          = u.inv * (V.transpose * (U.transpose * u.inv.transpose)) := by
            rw [← Matrix.transpose_mul, ← hu_val, u.inv_val, Matrix.transpose_one,
              Matrix.mul_one]
      _ = u.inv * ((V.transpose * U.transpose) * u.inv.transpose) := by
            rw [Matrix.mul_assoc]
      _ = u.inv * ((U * V) * u.inv.transpose) := by rw [h1]
      _ = (u.inv * U) * (V * u.inv.transpose) := by simp only [Matrix.mul_assoc]
      _ = V * u.inv.transpose := by rw [← hu_val, u.inv_val, Matrix.one_mul]
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := V * u.inv.transpose
  have huinvT : IsUnit u.inv.transpose :=
    ⟨⟨u.inv.transpose, U.transpose,
      by rw [← Matrix.transpose_mul, ← hu_val, u.val_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← hu_val, u.inv_val, Matrix.transpose_one]⟩, rfl⟩
  have hH_unit : IsUnit H := hV.mul huinvT
  have hcomm : ∀ M : Matrix (Fin 2) (Fin 2) K,
      crossBlockMat M * H = H * (crossBlockMat M).transpose := by
    intro M
    have hm := hsym M
    rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul] at hm
    calc
      crossBlockMat M * H
          = (u.inv * U) * (crossBlockMat M * (V * u.inv.transpose)) := by
            rw [← hu_val, u.inv_val, Matrix.one_mul]
      _ = u.inv * ((U * (crossBlockMat M * V)) * u.inv.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = u.inv * ((V.transpose * (crossBlockMat M).transpose * U.transpose) * u.inv.transpose) := by
            rw [← hm]
      _ = (u.inv * V.transpose) * ((crossBlockMat M).transpose * (U.transpose * u.inv.transpose)) := by
            simp only [Matrix.mul_assoc]
      _ = H * ((crossBlockMat M).transpose * 1) := by
            rw [hUV, ← Matrix.transpose_mul, ← hu_val, u.inv_val, Matrix.transpose_one]
      _ = H * (crossBlockMat M).transpose := by rw [Matrix.mul_one]
  exact cross_capacity_invertible_H_impossible H hH_unit hcomm

/-- Corollary (`cross_capacity.md` §3 L99, `h = 0`): over arbitrary `[Field K]`,
    `{crossBlockMat M | M : Mat₂(K)}` cannot be simultaneously diagonalized by any
    invertible `U, V : Mat₄(K)`. -/
theorem cross_capacity_simultaneous_diag_impossible
    (U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K)
    (hU : IsUnit U) (hV : IsUnit V)
    (hdiag : ∀ (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 × Fin 2),
      x ≠ y → (U * crossBlockMat M * V) x y = 0) :
    False := by
  apply cross_capacity_symmetric_factor_impossible U V hU hV
  intro M
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.transpose_apply]
  · simp [Matrix.transpose_apply, hdiag M x y hxy, hdiag M y x (Ne.symm hxy)]

/-- Arbitrary-`[Field K]` rank bound (`cross_capacity.md` §3 L102, `h = 3`):
    for any nonzero `D : Mat₂(K)`, `crossBlockMat D` has rank at least `2`. -/
theorem cross_capacity_nonzero_four_block_rank_ge_two
    (D : Matrix (Fin 2) (Fin 2) K) (hD : D ≠ 0) :
    2 ≤ (crossBlockMat D).rank := by
  have hex : ∃ a b : Fin 2, D a b ≠ 0 := by
    by_contra! hall
    apply hD
    ext a b
    exact hall a b
  obtain ⟨a, b, hab⟩ := hex
  let colVec : Fin 2 → ((Fin 2 × Fin 2) → K) :=
    fun k => (crossBlockMat D) *ᵥ Pi.single (b, k) (1 : K)
  have hcol_rng : ∀ k : Fin 2, colVec k ∈ (crossBlockMat D).mulVecLin.range :=
    fun k => ⟨Pi.single (b, k) (1 : K), rfl⟩
  have hcol_val : ∀ (k : Fin 2) (x : Fin 2 × Fin 2),
      colVec k x = if x.2 = k then D x.1 b else 0 := by
    intro k ⟨x1, x2⟩
    simp only [colVec, Matrix.mulVec, dotProduct, crossBlockMat]
    rw [Finset.sum_eq_single (b, k)]
    · by_cases hx2 : x2 = k <;> simp [hx2]
    · intro y _ hy
      simp [hy]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hli : LinearIndependent K colVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk := congrFun hc (a, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    rw [Fin.sum_univ_two] at hk
    fin_cases k
    · change c 0 * colVec 0 (a, 0) + c 1 * colVec 1 (a, 0) = 0 at hk
      rw [hcol_val 0 (a, 0), hcol_val 1 (a, 0)] at hk
      simp at hk
      dsimp
      exact hk.resolve_right hab
    · change c 0 * colVec 0 (a, 1) + c 1 * colVec 1 (a, 1) = 0 at hk
      rw [hcol_val 0 (a, 1), hcol_val 1 (a, 1)] at hk
      simp at hk
      dsimp
      exact hk.resolve_right hab
  let subVec : Fin 2 → (crossBlockMat D).mulVecLin.range :=
    fun k => ⟨colVec k, hcol_rng k⟩
  have hli_sub : LinearIndependent K subVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    apply Fintype.linearIndependent_iff.mp hli c _ k
    ext x
    have hx := congrFun (congrArg Subtype.val hc) x
    simpa [subVec] using hx
  have hsp := finrank_span_eq_card hli_sub
  rw [Fintype.card_fin] at hsp
  rw [← Matrix.finrank_range_mulVecLin]
  exact hsp.symm.trans_le (Submodule.finrank_le _)

end CrossCapacityFactorsW55

universe uK
section DoublePlaneCoreW64
variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private lemma trace_mul_vecMulVec_w64 {P Q : Type*} [Fintype P] [Fintype Q] (M : Matrix P Q K) (y : Q → K) (x₀ : P → K) : trace (M * vecMulVec y x₀) = x₀ ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
private lemma dotProduct_mulVec_eq_vecMul_w64 {P Q : Type*} [Fintype P] [Fintype Q] (x₀ : P → K) (M : Matrix P Q K) (y : Q → K) : x₀ ⬝ᵥ (M *ᵥ y) = (x₀ ᵥ* M) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
private lemma trace_vecMulVec_mul_w64 {P Q : Type*} [Fintype P] [Fintype Q] (a : P → K) (b : Q → K) (C : Matrix Q P K) : trace (vecMulVec a b * C) = b ⬝ᵥ (C *ᵥ a) := by rw [trace_mul_comm, trace_mul_vecMulVec_w64]
private lemma trace_vecMulVec_mul_vecMul_w64 {P Q : Type*} [Fintype P] [Fintype Q] (a : P → K) (b : Q → K) (C : Matrix Q P K) : trace (vecMulVec a b * C) = a ⬝ᵥ (b ᵥ* C) := by rw [trace_vecMulVec_mul_w64, dotProduct_mulVec_eq_vecMul_w64, dotProduct_comm]
/-- The `5`-D physical row-column cross `{M | ∃ f g, M = vecMulVec z₁ f + vecMulVec g x₀}`. -/
def crossSubspace (x₀ z₁ : Fin 3 → K) : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∃ f g : Fin 3 → K, M = vecMulVec z₁ f + vecMulVec g x₀}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨f₁, g₁, rfl⟩ ⟨f₂, g₂, rfl⟩; exact ⟨f₁ + f₂, g₁ + g₂, by ext r c; simp [vecMulVec]; ring⟩
  smul_mem' := by rintro r _ ⟨f, g, rfl⟩; exact ⟨r • f, r • g, by ext a b; simp [vecMulVec]; ring⟩
lemma mem_crossSubspace_transpose {x₀ z₁ : Fin 3 → K} {M : Matrix (Fin 3) (Fin 3) K} : M ∈ crossSubspace x₀ z₁ ↔ M.transpose ∈ crossSubspace z₁ x₀ := by
  constructor <;> rintro ⟨f, g, hM⟩ <;> refine ⟨g, f, ?_⟩ <;> [rw [hM]; rw [← M.transpose_transpose, hM]] <;> (ext r c; simp [vecMulVec]; ring)
lemma pair_col_elim_false_w64 (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (μ : I → K) (i₀ : I) (hμ0 : μ i₀ ≠ 0)
    (hsum0 : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      (∑ i : I, μ i * (trace (alg.U i * A) * trace (alg.V i * B))) = 0) : False := by
  let I' := {i : I // i ≠ i₀}
  let alg' : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I' := {
    U := fun i => alg.U i.1, V := fun i => alg.V i.1
    W := fun i => alg.W i.1 - (μ i.1 * (μ i₀)⁻¹) • alg.W i₀
    exact_formula := fun A B => by
      have hsub : trace (alg.U i₀ * A) * trace (alg.V i₀ * B) =
          -∑ i : I', (μ i.1 * (μ i₀)⁻¹) * (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) := by
        have h0 := hsum0 A B
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h0
        have h1 := eq_neg_of_add_eq_zero_left h0
        calc trace (alg.U i₀ * A) * trace (alg.V i₀ * B)
            = (μ i₀)⁻¹ * (μ i₀ * (trace (alg.U i₀ * A) * trace (alg.V i₀ * B))) := by
              rw [← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]
          _ = -∑ i ∈ Finset.univ.erase i₀, (μ i * (μ i₀)⁻¹) * (trace (alg.U i * A) * trace (alg.V i * B)) := by
              rw [h1, mul_neg, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
          _ = -∑ i : I', (μ i.1 * (μ i₀)⁻¹) * (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) := by
              congr 1; exact Finset.sum_subtype (Finset.univ.erase i₀) (fun _ => by simp) _
      have hf := alg.exact_formula A B
      change B * A = ∑ i : I, (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i at hf
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hsub, neg_smul, Finset.sum_smul] at hf
      change B * A = ∑ i : I', (trace (alg.U i.1 * A) * trace (alg.V i.1 * B)) •
        (alg.W i.1 - (μ i.1 * (μ i₀)⁻¹) • alg.W i₀)
      rw [hf, Finset.sum_subtype (Finset.univ.erase i₀) (fun _ => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ _)))
        (fun i => (trace (alg.U i * A) * trace (alg.V i * B)) • alg.W i), add_comm, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub, sub_eq_add_neg]; congr 2; rw [smul_smul]; congr 1; ring }
  have h21 := alg'.length_bound_twenty_one rfl rfl rfl
  have h20 : Fintype.card I' = 20 := by
    have hsp := Fintype.card_subtype_compl (fun i : I => i = i₀)
    have hu : Fintype.card {x : I // x = i₀} = 1 := Fintype.card_unique
    change Fintype.card I' = Fintype.card I - Fintype.card {x : I // x = i₀} at hsp
    rw [hl, hu] at hsp; exact hsp
  omega

lemma extend_vec_outside_span_w62 (S : Submodule K (Fin 3 → K)) (hS : finrank K S ≤ 2) :
    ∃ e : Fin 3 → K, e ∉ S := by
  by_contra! hall
  have hle : (⊤ : Submodule K (Fin 3 → K)) ≤ S := fun v _ => by
    rw [show v = ∑ i : Fin 3, v i • Pi.single i (1 : K) from by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact S.sum_mem fun i _ => S.smul_mem (v i) (hall (Pi.single i 1))
  have h3 := Submodule.finrank_mono hle
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  omega

lemma exists_unit_cols_from_pair_w62 (c₀ c₁ : Fin 3 → K) (hli : LinearIndependent K ![c₀, c₁]) :
    ∃ M : (Matrix (Fin 3) (Fin 3) K)ˣ,
      (fun i => (↑M : Matrix (Fin 3) (Fin 3) K) i 0) = c₀ ∧
      (fun i => (↑M : Matrix (Fin 3) (Fin 3) K) i 1) = c₁ := by
  have hdim2 : finrank K (Submodule.span K ({c₀, c₁} : Set (Fin 3 → K))) ≤ 2 := by
    have hsp : ({c₀, c₁} : Set (Fin 3 → K)) = Set.range ![c₀, c₁] := by
      ext x; simp [eq_comm]; exact or_comm
    rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨c₂, hc₂⟩ := extend_vec_outside_span_w62 (Submodule.span K {c₀, c₁}) hdim2
  have hli3 : LinearIndependent K ![c₀, c₁, c₂] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    have hf' : f 2 • c₂ = -(f 0 • c₀ + f 1 • c₁) := by
      have hs : (∑ k : Fin 3, f k • ![c₀, c₁, c₂] k) = f 0 • c₀ + f 1 • c₁ + f 2 • c₂ := by
        simp [Fin.sum_univ_three]
      rw [hs] at hf; exact eq_neg_of_add_eq_zero_right hf
    have f2 : f 2 = 0 := by
      by_contra h2; apply hc₂
      have hm : (f 2)⁻¹ • (f 2 • c₂) ∈ Submodule.span K ({c₀, c₁} : Set (Fin 3 → K)) := by
        rw [hf']; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
    have hs : (∑ k : Fin 3, f k • ![c₀, c₁, c₂] k) = f 0 • c₀ + f 1 • c₁ + f 2 • c₂ := by
      simp [Fin.sum_univ_three]
    rw [hs, f2, zero_smul, add_zero] at hf
    have h01 := LinearIndependent.pair_iff.mp hli (f 0) (f 1) hf
    intro k; fin_cases k <;> simp [h01.1, h01.2, f2]
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => ![c₀, c₁, c₂] j i)
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv' : ∑ j : Fin 3, v j • ![c₀, c₁, c₂] j = 0 := by
      rw [← show B *ᵥ v = ∑ j : Fin 3, v j • ![c₀, c₁, c₂] j from by
        ext i; simp [B, Matrix.mulVec, dotProduct, mul_comm]]
      exact LinearMap.mem_ker.mp hv
    ext j; exact Fintype.linearIndependent_iff.mp hli3 v hv' j
  let e := LinearEquiv.ofBijective B.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨⟨B, e.symm.toLinearMap.toMatrix', ?_, ?_⟩, rfl, rfl⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext e.apply_symm_apply
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext e.symm_apply_apply

lemma trace_repr_w62 {P Q : Type*} [Fintype P] [Fintype Q]
    (f : Matrix P Q K →ₗ[K] K) :
    ∃ M : Matrix Q P K, ∀ X : Matrix P Q K, f X = trace (M * X) := by
  obtain ⟨M, hM, _⟩ := MMRank.exists_unique_trace_representation f
  exact ⟨M, fun X => by rw [hM X, trace_mul_comm]⟩

end DoublePlaneCoreW64

end MMRank.ExactAlgorithm
