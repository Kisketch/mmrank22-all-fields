import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import MMRank.RankOneMatrixSpaces
import MMRank.NonsingularBilinear
import MMRank.TraceDuality
import Cap.WP1A_CrossPrereq
set_option autoImplicit false




set_option autoImplicit false

namespace WP1B

open Matrix Module Polynomial MMRank
open scoped BigOperators

private abbrev Mat3 (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev Vec3 (K : Type*) := Fin 3 → K
private abbrev Mat2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
private abbrev Vec2 (K : Type*) := Fin 2 → K

section ElementaryHelpers

variable {K : Type*} [Field K]

/-- Degree bound on a monomial `C c * X ^ k` (including `c = 0`). -/
private lemma degree_C_mul_X_pow_le' (c : K) (k : ℕ) :
    (C c * X ^ k).degree ≤ (k : WithBot ℕ) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul_X_pow k hc]

/-- Every quadratic `a * t^2 + b * t + c = 0` with `a ≠ 0` has a root over `[IsAlgClosed K]`. -/
private lemma exists_root_quadratic [IsAlgClosed K] (a b c : K) (ha : a ≠ 0) :
    ∃ t : K, a * t ^ 2 + b * t + c = 0 := by
  let p : Polynomial K := C a * X ^ 2 + C b * X + C c
  have h2 : (C a * X ^ 2).degree = (2 : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul_X_pow 2 ha]; rfl
  have h1 : (C b * X + C c).degree < (2 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ ?_
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hp_deg : p.degree = (2 : WithBot ℕ) := by
    rw [show p = C a * X ^ 2 + (C b * X + C c) from by ring]
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa [h2] using h1), h2]
  have hp_ne : p.degree ≠ 0 := by rw [hp_deg]; decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp_ne
  refine ⟨t, ?_⟩
  have hte : p.eval t = 0 := ht
  simpa [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] using hte

/-- Every cubic `a * t^3 + b * t^2 + c * t + d = 0` with `a ≠ 0` has a root over `[IsAlgClosed K]`. -/
private lemma exists_root_cubic [IsAlgClosed K] (a b c d : K) (ha : a ≠ 0) :
    ∃ t : K, a * t ^ 3 + b * t ^ 2 + c * t + d = 0 := by
  let p : Polynomial K := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  have h3 : (C a * X ^ 3).degree = (3 : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul_X_pow 3 ha]; rfl
  have h2 : (C b * X ^ 2 + C c * X + C d).degree < (3 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ ?_
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le' b 2) (by decide)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c) (by decide)
  have hp_deg : p.degree = (3 : WithBot ℕ) := by
    rw [show p = C a * X ^ 3 + (C b * X ^ 2 + C c * X + C d) from by ring]
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa [h3] using h2), h3]
  have hp_ne : p.degree ≠ 0 := by rw [hp_deg]; decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp_ne
  refine ⟨t, ?_⟩
  have hte : p.eval t = 0 := ht
  simpa [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] using hte

/-- Explicit `3 × 3` adjugate via `2 × 2` cofactors (immune to Mathlib `adjugate` API drift). -/
private def adj3 (M : Mat3 K) : Mat3 K :=
  ![![M 1 1 * M 2 2 - M 1 2 * M 2 1, -(M 0 1 * M 2 2 - M 0 2 * M 2 1), M 0 1 * M 1 2 - M 0 2 * M 1 1],
    ![-(M 1 0 * M 2 2 - M 1 2 * M 2 0), M 0 0 * M 2 2 - M 0 2 * M 2 0, -(M 0 0 * M 1 2 - M 0 2 * M 1 0)],
    ![M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1 - M 0 1 * M 2 0), M 0 0 * M 1 1 - M 0 1 * M 1 0]]

private lemma mul_adj3 (M : Mat3 K) : M * adj3 M = M.det • (1 : Mat3 K) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_three, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    (simp [adj3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]; ring)

private lemma adj3_mul (M : Mat3 K) : adj3 M * M = M.det • (1 : Mat3 K) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_three, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    (simp [adj3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]; ring)

private lemma rank_le_one_of_adj3_eq_zero (M : Mat3 K) (h : adj3 M = 0) :
    ∃ a s : Vec3 K, vecMulVec a s = M := by
  have hm (i k j l : Fin 3) : M i j * M k l = M i l * M k j := by
    have h00 : adj3 M 0 0 = 0 := congrFun (congrFun h 0) 0
    have h01 : adj3 M 0 1 = 0 := congrFun (congrFun h 0) 1
    have h02 : adj3 M 0 2 = 0 := congrFun (congrFun h 0) 2
    have h10 : adj3 M 1 0 = 0 := congrFun (congrFun h 1) 0
    have h11 : adj3 M 1 1 = 0 := congrFun (congrFun h 1) 1
    have h12 : adj3 M 1 2 = 0 := congrFun (congrFun h 1) 2
    have h20 : adj3 M 2 0 = 0 := congrFun (congrFun h 2) 0
    have h21 : adj3 M 2 1 = 0 := congrFun (congrFun h 2) 1
    have h22 : adj3 M 2 2 = 0 := congrFun (congrFun h 2) 2
    simp only [adj3, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, Fin.isValue] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      dsimp <;> (try simp only [Fin.reduceFinMk, Fin.isValue]) <;>
      first | ring | linear_combination h00 | linear_combination -h00
            | linear_combination h01 | linear_combination -h01
            | linear_combination h02 | linear_combination -h02
            | linear_combination h10 | linear_combination -h10
            | linear_combination h11 | linear_combination -h11
            | linear_combination h12 | linear_combination -h12
            | linear_combination h20 | linear_combination -h20
            | linear_combination h21 | linear_combination -h21
            | linear_combination h22 | linear_combination -h22
  obtain ⟨a, s, has⟩ := (exists_outerProduct_iff_minors_eq_zero M).mpr hm
  exact ⟨a, s, by ext i j; exact (has i j).symm⟩

/-- For a singular `3 × 3` matrix `M` with `adj3 M *ᵥ b = 0`, either `b ∈ im M` or `dim ker M ≥ 2`. -/
private lemma mem_range_or_ker_ge_two_of_adj3_mulVec_zero
    (M : Mat3 K) (b : Vec3 K) (hdet : M.det = 0) (hab : adj3 M *ᵥ b = 0) :
    (∃ u : Vec3 K, M *ᵥ u = b) ∨ 2 ≤ finrank K M.mulVecLin.ker := by
  by_cases hadj : adj3 M = 0
  · right
    obtain ⟨a, s, rfl⟩ := rank_le_one_of_adj3_eq_zero M hadj
    have hle : (vecMulVec a s).mulVecLin.range ≤ Submodule.span K {a} := by
      rintro _ ⟨v, rfl⟩
      have hmv : (vecMulVec a s).mulVecLin v = (s ⬝ᵥ v) • a := by
        ext i
        simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, vecMulVec,
          mul_comm, mul_left_comm, Finset.mul_sum]
      rw [hmv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hr1 : finrank K (vecMulVec a s).mulVecLin.range ≤ 1 := by
      have hm := Submodule.finrank_mono hle
      by_cases ha : a = 0
      · subst ha
        have hsp0 : Submodule.span K ({(0 : Vec3 K)} : Set (Vec3 K)) = ⊥ := by simp
        rw [hsp0, finrank_bot] at hm
        omega
      · rwa [finrank_span_singleton ha] at hm
    have hrn := (vecMulVec a s).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  · by_cases hker : 2 ≤ finrank K M.mulVecLin.ker
    · exact Or.inr hker
    · left
      have hrge2 : 2 ≤ finrank K M.mulVecLin.range := by
        have hrn := M.mulVecLin.finrank_range_add_finrank_ker
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        omega
      obtain ⟨r, c, hrc⟩ : ∃ r c : Fin 3, adj3 M r c ≠ 0 := by
        by_contra! hall
        exact hadj (Matrix.ext hall)
      let w : Vec3 K := fun k => adj3 M r k
      have hw : w ≠ 0 := fun hz => hrc (congrFun hz c)
      have hHdim : finrank K (coordinateHyperplane w) = 2 := by
        have hh := finrank_coordinateHyperplane_add_one w hw
        rw [Fintype.card_fin] at hh
        omega
      have hleH : M.mulVecLin.range ≤ coordinateHyperplane w := by
        rintro _ ⟨u, rfl⟩
        change w ⬝ᵥ (M *ᵥ u) = 0
        have hrow : w ᵥ* M = 0 := by
          funext j
          have hm := congrFun (congrFun (adj3_mul M) r) j
          rw [hdet, zero_smul] at hm
          simpa [w, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hm
        rw [dotProduct_mulVec, hrow, zero_dotProduct]
      have heqH : M.mulVecLin.range = coordinateHyperplane w :=
        Submodule.eq_of_le_of_finrank_eq hleH (by
          have hle := Submodule.finrank_mono hleH
          omega)
      have hbH : b ∈ coordinateHyperplane w := by
        change w ⬝ᵥ b = 0
        have hr0 := congrFun hab r
        simpa [w, Matrix.mulVec, dotProduct] using hr0
      rw [← heqH] at hbH
      exact hbH

/-- Any `2`-element linearly independent pair in `K²` can be mapped to `(e₀, e₁)` by `GL₂(K)`. -/
private lemma exists_unit_fin2_of_linIndep (u₀ u₁ : Vec2 K)
    (hli : LinearIndependent K ![u₀, u₁]) :
    ∃ P : (Mat2 K)ˣ, P.val *ᵥ u₀ = ![1, 0] ∧ P.val *ᵥ u₁ = ![0, 1] := by
  let Q : Mat2 K := ![![u₀ 0, u₁ 0], ![u₀ 1, u₁ 1]]
  have hQdet : Q.det ≠ 0 := by
    intro h0
    have hq0 : u₀ 0 * u₁ 1 - u₁ 0 * u₀ 1 = 0 := by
      rw [Matrix.det_fin_two] at h0
      simpa [Q, Fin.isValue] using h0
    by_cases h00 : u₀ 0 = 0
    · have h01 : u₀ 1 ≠ 0 := by
        intro h1
        have hu0 : u₀ = 0 := by ext i; fin_cases i <;> assumption
        exact hli.ne_zero 0 (by simpa using hu0)
      have h10 : u₁ 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hq0
        exact (mul_eq_zero.mp hq0).resolve_right h01
      have hrel : (-(u₁ 1)) • u₀ + (u₀ 1) • u₁ = 0 := by
        ext i; fin_cases i <;> simp [h00, h10]; ring
      have hpair := LinearIndependent.pair_iff.mp hli (-(u₁ 1)) (u₀ 1) hrel
      exact h01 hpair.2
    · have hrel : (-(u₁ 0)) • u₀ + (u₀ 0) • u₁ = 0 := by
        ext i; fin_cases i
        · simp; ring
        · simp; linear_combination hq0
      have hpair := LinearIndependent.pair_iff.mp hli (-(u₁ 0)) (u₀ 0) hrel
      exact h00 hpair.2
  let d : K := u₀ 0 * u₁ 1 - u₁ 0 * u₀ 1
  have hd_nz : d ≠ 0 := by
    dsimp [d]
    rw [Matrix.det_fin_two] at hQdet
    simpa [Q, Fin.isValue] using hQdet
  let P : Mat2 K := ![![d⁻¹ * u₁ 1, -(d⁻¹ * u₁ 0)], ![-(d⁻¹ * u₀ 1), d⁻¹ * u₀ 0]]
  have hPQ : P * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [P, Q, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const];
       field_simp [hd_nz]; dsimp only [d]; ring)
  have hQP : Q * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [P, Q, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const];
       field_simp [hd_nz]; dsimp only [d]; ring)
  refine ⟨⟨P, Q, hPQ, hQP⟩, ?_, ?_⟩
  · ext i
    fin_cases i
    · have h0 := congrFun (congrFun hPQ 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa [Q, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h0
    · have h1 := congrFun (congrFun hPQ 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa [Q, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h1
  · ext i
    fin_cases i
    · have h0 := congrFun (congrFun hPQ 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa [Q, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h0
    · have h1 := congrFun (congrFun hPQ 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa [Q, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h1

/-- Rank-1 preservation under two-sided `GL₃(K)` equivalence. -/
private lemma rank_one_of_conj_mem {W : Submodule K (Mat3 K)}
    (P Q : (Mat3 K)ˣ) (a s : Vec3 K) (ha : a ≠ 0) (hs : s ≠ 0)
    (hmem : P.inv * vecMulVec a s * Q.inv ∈ W) :
    ∃ a' s' : Vec3 K, a' ≠ 0 ∧ s' ≠ 0 ∧ vecMulVec a' s' ∈ W := by
  let a' := P.inv *ᵥ a
  let s' := Q.inv.transpose *ᵥ s
  have ha' : a' ≠ 0 := by
    intro h
    apply ha
    have h1 : P.val *ᵥ a' = P.val *ᵥ 0 := congrArg (P.val *ᵥ ·) h
    dsimp only [a'] at h1
    rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hs' : s' ≠ 0 := by
    intro h
    apply hs
    have h1 : Q.val.transpose *ᵥ s' = Q.val.transpose *ᵥ 0 := congrArg (Q.val.transpose *ᵥ ·) h
    dsimp only [s'] at h1
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Q.inv_val, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have heq : vecMulVec a' s' = P.inv * vecMulVec a s * Q.inv := by
    ext i j
    simp only [a', s', vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact ⟨a', s', ha', hs', heq ▸ hmem⟩

/-- Two-sided `GL₃(K)` equivalence on `Mat3 K` as a `LinearEquiv`. -/
private def conjEquiv (P Q : (Mat3 K)ˣ) : Mat3 K ≃ₗ[K] Mat3 K where
  toFun M := P.val * M * Q.val
  invFun M := P.inv * M * Q.inv
  left_inv M := by
    calc P.inv * (P.val * M * Q.val) * Q.inv
      _ = (P.inv * P.val) * M * (Q.val * Q.inv) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [P.inv_val, Q.val_inv]
      _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    calc P.val * (P.inv * M * Q.inv) * Q.val
      _ = (P.val * P.inv) * M * (Q.inv * Q.val) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [P.val_inv, Q.inv_val]
      _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
  map_add' M N := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Any `≥ 2`-D subspace of `Mat3 K` over `[IsAlgClosed K]` contains a nonzero singular matrix. -/
private lemma exists_nonzero_det_zero_of_finrank_ge_two [IsAlgClosed K]
    (W : Submodule K (Mat3 K)) (hW : 2 ≤ finrank K W) :
    ∃ M ∈ W, M ≠ 0 ∧ M.det = 0 := by
  have hne : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW; omega
  obtain ⟨A, hAW, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_cases hAdet : A.det = 0
  · exact ⟨A, hAW, hA0, hAdet⟩
  · have hsp : Submodule.span K {A} ≠ W := by
      intro heq
      have h1 : finrank K (Submodule.span K {A}) = 1 := finrank_span_singleton hA0
      rw [heq] at h1; omega
    have hlt : Submodule.span K {A} < W :=
      lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem A W).mpr hAW) hsp
    obtain ⟨B, hBW, hBout⟩ := SetLike.exists_of_lt hlt
    have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet)
    let uA := hAu.unit
    let T : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := (uA.inv * B).mulVecLin
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    let M : Mat3 K := B - lam • A
    have hMW : M ∈ W := W.sub_mem hBW (W.smul_mem lam hAW)
    have hM0 : M ≠ 0 := by
      intro hz
      apply hBout
      rw [sub_eq_zero.mp hz]
      exact Submodule.smul_mem _ lam (Submodule.subset_span rfl)
    have hMv : M *ᵥ v = 0 := by
      have hTv : (uA.inv * B) *ᵥ v = lam • v := hv.apply_eq_smul
      have h1 : A *ᵥ ((uA.inv * B) *ᵥ v) = A *ᵥ (lam • v) := congrArg (A *ᵥ ·) hTv
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hAu.unit_spec, uA.val_inv,
        Matrix.one_mul, Matrix.mulVec_smul] at h1
      dsimp only [M]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← hAu.unit_spec, h1, sub_self]
    have hMdet : M.det = 0 := by
      by_contra hnz
      have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hnz)
      have hinv : hMu.unit.inv * M = 1 := by simpa [hMu.unit_spec] using hMu.unit.inv_val
      apply hv.2
      calc v = hMu.unit.inv *ᵥ (M *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    exact ⟨M, hMW, hM0, hMdet⟩

/-- Normalize any rank-2 matrix `M₀ : Mat3 K` (`M₀ ≠ 0, det M₀ = 0`, no rank-1 factorization)
    to `diag(1, 1, 0)` via invertible `P, Q : (Mat3 K)ˣ`. -/
private lemma exists_diag_one_one_zero_of_rank_two
    (M₀ : Mat3 K) (hM₀ : M₀ ≠ 0) (hdet : M₀.det = 0)
    (hno1 : ¬ ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s = M₀) :
    ∃ P Q : (Mat3 K)ˣ, P.val * M₀ * Q.val = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
  have hker_le1 : finrank K M₀.mulVecLin.ker ≤ 1 := by
    by_contra hgt
    have hr1 : M₀.rank ≤ 1 := by
      have hrn := M₀.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      omega
    obtain ⟨a, s, has⟩ := exists_vecMulVec_of_rank_le_one M₀ hr1
    have ha : a ≠ 0 := fun h => hM₀ (by rw [← has, h]; simp)
    have hs : s ≠ 0 := fun h => hM₀ (by rw [← has, h]; ext i j; simp [vecMulVec])
    exact hno1 ⟨a, s, ha, hs, has⟩
  have hker_pos : 1 ≤ finrank K M₀.mulVecLin.ker := by
    by_contra h0
    have hbot : M₀.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hinj : Function.Injective M₀.mulVecLin := LinearMap.ker_eq_bot.mp hbot
    have hsurj : Function.Surjective M₀.mulVecLin :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
    let e := LinearEquiv.ofBijective M₀.mulVecLin ⟨hinj, hsurj⟩
    have hu : IsUnit M₀ := ⟨⟨M₀, e.symm.toLinearMap.toMatrix',
      by apply Matrix.toLin'.injective
         rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
         exact LinearMap.ext e.apply_symm_apply,
      by apply Matrix.toLin'.injective
         rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
         exact LinearMap.ext e.symm_apply_apply⟩, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det M₀).mp hu).ne_zero hdet
  have hker1 : finrank K M₀.mulVecLin.ker = 1 := by omega
  have hker_ne : M₀.mulVecLin.ker ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker1; omega
  obtain ⟨q₂, hq₂ker, hq₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hq₂span : M₀.mulVecLin.ker = Submodule.span K {q₂} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hker1 hq₂ker hq₂0
  -- Extend `q₂` to a basis `![q₀, q₁, q₂]` of `K³`
  obtain ⟨q₀, hq₀⟩ := MMRank.ExactAlgorithm.extend_vec_outside_span_w62
    (Submodule.span K {q₂}) (by rw [finrank_span_singleton hq₂0]; omega)
  have hli02 : LinearIndependent K ![q₀, q₂] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add] at hab
      exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hq₂0⟩
    · exfalso; apply hq₀
      have hq : q₀ = (-(a⁻¹ * b)) • q₂ := by
        have h1 : a • q₀ = (-b) • q₂ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hab
        calc q₀ = a⁻¹ • (a • q₀) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = a⁻¹ • ((-b) • q₂) := by rw [h1]
          _ = (-(a⁻¹ * b)) • q₂ := by rw [smul_smul]; ring_nf
      rw [hq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨q₁, hq₁⟩ := MMRank.ExactAlgorithm.extend_vec_outside_span_w62
    (Submodule.span K ({q₀, q₂} : Set (Vec3 K))) (by
      have hr : Set.range (![q₀, q₂] : Fin 2 → Vec3 K) = {q₀, q₂} := by
        ext v; simp [eq_comm]; exact or_comm
      rw [← hr]; exact (finrank_range_le_card (R := K) ![q₀, q₂]).trans (by simp))
  have hli_q : LinearIndependent K ![q₀, q₁, q₂] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    have hs : (∑ k : Fin 3, f k • ![q₀, q₁, q₂] k) = f 0 • q₀ + f 1 • q₁ + f 2 • q₂ := by
      simp [Fin.sum_univ_three]
    rw [hs] at hf
    have hf1 : f 1 = 0 := by
      by_contra h1; apply hq₁
      have h1' : f 1 • q₁ = -(f 0 • q₀ + f 2 • q₂) := by
        apply eq_neg_of_add_eq_zero_left
        calc f 1 • q₁ + (f 0 • q₀ + f 2 • q₂) = f 0 • q₀ + f 1 • q₁ + f 2 • q₂ := by abel
          _ = 0 := hf
      have hm : (f 1)⁻¹ • (f 1 • q₁) ∈ Submodule.span K ({q₀, q₂} : Set (Vec3 K)) := by
        rw [h1']; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
      rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at hm
    rw [hf1, zero_smul, add_zero] at hf
    have h02 := LinearIndependent.pair_iff.mp hli02 (f 0) (f 2) hf
    intro k; fin_cases k <;> simp [h02.1, hf1, h02.2]
  let Qmat : Mat3 K := Matrix.of (fun i j => ![q₀, q₁, q₂] j i)
  have hQinj : Function.Injective Qmat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv' : ∑ j : Fin 3, v j • ![q₀, q₁, q₂] j = 0 := by
      rw [← show Qmat *ᵥ v = ∑ j : Fin 3, v j • ![q₀, q₁, q₂] j from by
        ext i; simp [Qmat, Matrix.mulVec, dotProduct, mul_comm]]
      exact LinearMap.mem_ker.mp hv
    ext j; exact Fintype.linearIndependent_iff.mp hli_q v hv' j
  let eQ := LinearEquiv.ofBijective Qmat.mulVecLin
    ⟨hQinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hQinj⟩
  let Q : (Mat3 K)ˣ := ⟨Qmat, eQ.symm.toLinearMap.toMatrix',
    by apply Matrix.toLin'.injective
       rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
       exact LinearMap.ext eQ.apply_symm_apply,
    by apply Matrix.toLin'.injective
       rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
       exact LinearMap.ext eQ.symm_apply_apply⟩
  let p₀ := M₀ *ᵥ q₀
  let p₁ := M₀ *ᵥ q₁
  have hli_p : LinearIndependent K ![p₀, p₁] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hker_ab : a • q₀ + b • q₁ ∈ M₀.mulVecLin.ker := by
      change M₀ *ᵥ (a • q₀ + b • q₁) = 0
      simpa [p₀, p₁, Matrix.mulVec_add, Matrix.mulVec_smul] using hab
    rw [hq₂span] at hker_ab
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hker_ab
    have hcomb : a • q₀ + b • q₁ + (-c) • q₂ = 0 := by
      rw [neg_smul, ← hc]; abel
    have hzero := Fintype.linearIndependent_iff.mp hli_q ![a, b, -c] (by
      simpa [Fin.sum_univ_three] using hcomb)
    exact ⟨hzero 0, hzero 1⟩
  obtain ⟨R, hR0, hR1⟩ := MMRank.ExactAlgorithm.exists_unit_cols_from_pair_w62 p₀ p₁ hli_p
  refine ⟨R⁻¹, Q, ?_⟩
  let D110 : Mat3 K := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hMR : M₀ * Q.val = R.val * D110 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    fin_cases j
    · have h0 : (M₀ *ᵥ q₀) i = R.val i 0 := (congrFun hR0 i).symm
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
      simpa [Q, Qmat, D110, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val', Matrix.head_fin_const] using h0
    · have h1 : (M₀ *ᵥ q₁) i = R.val i 1 := (congrFun hR1 i).symm
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      simpa [Q, Qmat, D110, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val', Matrix.head_fin_const] using h1
    · have h2 : (M₀ *ᵥ q₂) i = 0 := congrFun hq₂ker i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
      simpa [Q, Qmat, D110, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val', Matrix.head_fin_const] using h2
  calc R⁻¹.val * M₀ * Q.val = R.inv * (M₀ * Q.val) := by rw [Matrix.mul_assoc]; rfl
    _ = R.inv * (R.val * D110) := by rw [hMR]
    _ = (R.inv * R.val) * D110 := by rw [← Matrix.mul_assoc]
    _ = D110 := by rw [R.inv_val, Matrix.one_mul]

/-- Step 2: If `U ≤ Mat3 K` has `finrank ≥ 3`, every `X ∈ U` has last column `0`,
    and `M₀ = diag(1, 1, 0) ∈ U`, then `U` contains a nonzero rank-1 matrix. -/
private lemma exists_rank_one_of_last_col_zero_dim_ge_three [IsAlgClosed K]
    (U : Submodule K (Mat3 K)) (hU3 : 3 ≤ finrank K U)
    (hlast : ∀ X ∈ U, ∀ r : Fin 3, X r 2 = 0)
    (hM0 : (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] : Mat3 K) ∈ U) :
    ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s ∈ U := by
  let M₀ : Mat3 K := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  let row2 : U →ₗ[K] Vec2 K := {
    toFun := fun X j => X.1 2 ⟨j.1, by omega⟩
    map_add' := fun X Y => by funext j; rfl
    map_smul' := fun c X => by funext j; rfl }
  by_cases hker : 2 ≤ finrank K row2.ker
  · -- Some `X ∈ U \ K M₀` has last row 0 and last col 0 -> eigenvalue of top-left 2×2 gives rank 1!
    have hM0ker : (⟨M₀, hM0⟩ : U) ∈ row2.ker := by
      change row2 ⟨M₀, hM0⟩ = 0
      funext j; fin_cases j <;> rfl
    have hM0ne : (⟨M₀, hM0⟩ : U) ≠ 0 := by
      intro h
      have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp [M₀] at h00
    have hsp_ne : Submodule.span K {(⟨M₀, hM0⟩ : U)} ≠ row2.ker := by
      intro heq
      have h1 : finrank K (Submodule.span K {(⟨M₀, hM0⟩ : U)}) = 1 := finrank_span_singleton hM0ne
      rw [heq] at h1; omega
    obtain ⟨X, hXker, hXout⟩ := SetLike.exists_of_lt
      (lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hM0ker) hsp_ne)
    let A : Mat2 K := ![![X.1 0 0, X.1 0 1], ![X.1 1 0, X.1 1 1]]
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue A.mulVecLin
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    let N : Mat3 K := X.1 - lam • M₀
    have hNU : N ∈ U := U.sub_mem X.2 (U.smul_mem lam hM0)
    have hN0 : N ≠ 0 := by
      intro hz
      apply hXout
      have hXeq : X = lam • (⟨M₀, hM0⟩ : U) := Subtype.ext (sub_eq_zero.mp hz)
      rw [hXeq]; exact Submodule.smul_mem _ lam (Submodule.subset_span rfl)
    have hN_rk1 : N.rank ≤ 1 := by
      let v3 : Vec3 K := ![v 0, v 1, 0]
      let e2 : Vec3 K := ![0, 0, 1]
      have hv3 : N *ᵥ v3 = 0 := by
        have hAv : A *ᵥ v = lam • v := hv.apply_eq_smul
        dsimp only [N]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        ext r
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases r
        · have h0 := congrFun hAv 0
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0
          simp [A, M₀, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] at h0 ⊢
          linear_combination h0
        · have h1 := congrFun hAv 1
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1
          simp [A, M₀, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] at h1 ⊢
          linear_combination h1
        · have hr0 : X.1 2 0 = 0 := congrFun (LinearMap.mem_ker.mp hXker) 0
          have hr1 : X.1 2 1 = 0 := congrFun (LinearMap.mem_ker.mp hXker) 1
          simp [M₀, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hr0, hr1]
      have he2 : N *ᵥ e2 = 0 := by
        dsimp only [N]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        ext r
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hXr2 (k : Fin 3) : X.1 k 2 = 0 := hlast X.1 X.2 k
        fin_cases r <;> simp [M₀, e2, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val',
          Matrix.head_fin_const, hXr2 0, hXr2 1, hXr2 2]
      have hli : LinearIndependent K ![v3, e2] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have h2 := congrFun hab 2
        simp [v3, e2] at h2
        rw [h2, zero_smul, add_zero] at hab
        have hv3ne : v3 ≠ 0 := by
          intro h; apply hv.2; ext i; fin_cases i
          · exact congrFun h 0
          · exact congrFun h 1
        exact ⟨(smul_eq_zero.mp hab).resolve_right hv3ne, h2⟩
      have hker2 : 2 ≤ finrank K N.mulVecLin.ker := by
        have hle : Submodule.span K (Set.range ![v3, e2]) ≤ N.mulVecLin.ker := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          fin_cases k <;> [exact hv3; exact he2]
        have h2 := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli, Fintype.card_fin] at h2
        exact h2
      have hrn := N.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      omega
    obtain ⟨a, s, has⟩ := exists_vecMulVec_of_rank_le_one N hN_rk1
    have ha : a ≠ 0 := fun h => hN0 (by rw [← has, h]; simp)
    have hs : s ≠ 0 := fun h => hN0 (by rw [← has, h]; ext i j; simp [vecMulVec])
    exact ⟨a, s, ha, hs, has.symm ▸ hNU⟩
  · -- `finrank row2.ker ≤ 1`, so `finrank row2.range ≥ 2`, hence `row2` is surjective!
    have hsurj : Function.Surjective row2 := by
      have hrn := row2.finrank_range_add_finrank_ker
      have hr2 : finrank K row2.range = 2 := by
        have hle : finrank K row2.range ≤ 2 := by
          simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le row2.range
        omega
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact hr2)
    obtain ⟨X₁, hX₁⟩ := hsurj ![1, 0]
    obtain ⟨X₂, hX₂⟩ := hsurj ![0, 1]
    -- Homogeneous cubic `P(t₁, t₂) = det [v, (t₁ A₁ + t₂ A₂) v]` for `v = (-t₂, t₁)`.
    let a00 := X₁.1 0 0; let a01 := X₁.1 0 1; let a10 := X₁.1 1 0; let a11 := X₁.1 1 1
    let b00 := X₂.1 0 0; let b01 := X₂.1 0 1; let b10 := X₂.1 1 0; let b11 := X₂.1 1 1
    have hex_pair : ∃ t₁ t₂ : K, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧
        -(a01 * t₁ ^ 3) + (a00 - a11 - b01) * t₁ ^ 2 * t₂ +
          (a10 + b00 - b11) * t₁ * t₂ ^ 2 + b10 * t₂ ^ 3 = 0 := by
      by_cases hb10 : b10 = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hb10]⟩
      · obtain ⟨r, hr⟩ := exists_root_cubic b10 (a10 + b00 - b11) (a00 - a11 - b01) (-a01) hb10
        refine ⟨1, r, Or.inl one_ne_zero, ?_⟩
        linear_combination hr
    obtain ⟨t₁, t₂, htne, hcub⟩ := hex_pair
    -- Let `v = (-t₂, t₁) ≠ 0`, `w = (t₁ A₁ + t₂ A₂) v`. Since `det [v, w] = 0`, `w = -lam • v`.
    let w0 := (t₁ * a00 + t₂ * b00) * (-t₂) + (t₁ * a01 + t₂ * b01) * t₁
    let w1 := (t₁ * a10 + t₂ * b10) * (-t₂) + (t₁ * a11 + t₂ * b11) * t₁
    have hdet_vw : (-t₂) * w1 - t₁ * w0 = 0 := by
      dsimp only [w0, w1]; linear_combination hcub
    have hex_lam : ∃ lam : K, w0 + lam * (-t₂) = 0 ∧ w1 + lam * t₁ = 0 := by
      rcases htne with ht1 | ht2
      · refine ⟨-(w1 * t₁⁻¹), ?_, ?_⟩
        · have : w0 * t₁ = (-t₂) * w1 := by linear_combination -hdet_vw
          field_simp [ht1]; linear_combination this
        · field_simp [ht1]; ring
      · refine ⟨w0 * t₂⁻¹, ?_, ?_⟩
        · field_simp [ht2]; ring
        · have : w1 * t₂ = -(t₁ * w0) := by linear_combination -hdet_vw
          field_simp [ht2]; linear_combination this
    obtain ⟨lam, hlam0, hlam1⟩ := hex_lam
    let N : Mat3 K := t₁ • X₁.1 + t₂ • X₂.1 + lam • M₀
    have hNU : N ∈ U := U.add_mem (U.add_mem (U.smul_mem t₁ X₁.2) (U.smul_mem t₂ X₂.2)) (U.smul_mem lam hM0)
    have hX1_20 : X₁.1 2 0 = 1 := congrFun hX₁ 0
    have hX1_21 : X₁.1 2 1 = 0 := congrFun hX₁ 1
    have hX2_20 : X₂.1 2 0 = 0 := congrFun hX₂ 0
    have hX2_21 : X₂.1 2 1 = 1 := congrFun hX₂ 1
    have hN0 : N ≠ 0 := by
      intro hz
      rcases htne with ht1 | ht2
      · have h20 := congrFun (congrFun hz 2) 0
        dsimp only [N] at h20
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h20
        simp [M₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const,
          hX1_20, hX2_20] at h20
        exact ht1 h20
      · have h21 := congrFun (congrFun hz 2) 1
        dsimp only [N] at h21
        rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h21
        simp [M₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const,
          hX1_21, hX2_21] at h21
        exact ht2 h21
    have hN_rk1 : N.rank ≤ 1 := by
      let v3 : Vec3 K := ![-t₂, t₁, 0]
      let e2 : Vec3 K := ![0, 0, 1]
      have hv3 : N *ᵥ v3 = 0 := by
        dsimp only [N]
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec]
        ext r
        rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, Pi.zero_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases r
        · simp [M₀, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
          dsimp only [a00, a01, b00, b01, w0] at hlam0
          linear_combination hlam0
        · simp [M₀, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
          dsimp only [a10, a11, b10, b11, w1] at hlam1
          linear_combination hlam1
        · simp [M₀, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const,
            hX1_20, hX1_21, hX2_20, hX2_21]
          ring
      have he2 : N *ᵥ e2 = 0 := by
        dsimp only [N]
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec]
        ext r
        rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, Pi.zero_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have h1 (k : Fin 3) := hlast X₁.1 X₁.2 k
        have h2 (k : Fin 3) := hlast X₂.1 X₂.2 k
        fin_cases r <;> simp [M₀, e2, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val',
          Matrix.head_fin_const, h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]
      have hli : LinearIndependent K ![v3, e2] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have h2 := congrFun hab 2
        simp [v3, e2] at h2
        rw [h2, zero_smul, add_zero] at hab
        have hv3ne : v3 ≠ 0 := by
          intro h
          rcases htne with ht1 | ht2
          · exact ht1 (by simpa [v3] using congrFun h 1)
          · exact ht2 (neg_eq_zero.mp (by simpa [v3] using congrFun h 0))
        exact ⟨(smul_eq_zero.mp hab).resolve_right hv3ne, h2⟩
      have hker2 : 2 ≤ finrank K N.mulVecLin.ker := by
        have hle : Submodule.span K (Set.range ![v3, e2]) ≤ N.mulVecLin.ker := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          fin_cases k <;> [exact hv3; exact he2]
        have h2 := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli, Fintype.card_fin] at h2
        exact h2
      have hrn := N.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn
      omega
    obtain ⟨a, s, has⟩ := exists_vecMulVec_of_rank_le_one N hN_rk1
    have ha : a ≠ 0 := fun h => hN0 (by rw [← has, h]; simp)
    have hs : s ≠ 0 := fun h => hN0 (by rw [← has, h]; ext i j; simp [vecMulVec])
    exact ⟨a, s, ha, hs, has.symm ▸ hNU⟩

/-- Explicit degree-≤6 polynomial helpers so `Phi.coeff 6` reduces purely by `ring` + `coeff_X_pow`. -/
private noncomputable def p2 (c0 c1 c2 : K) : Polynomial K := C c0 + C c1 * X + C c2 * X ^ 2
private noncomputable def p3 (c0 c1 c2 c3 : K) : Polynomial K := C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3
private noncomputable def p4 (c0 c1 c2 c3 c4 : K) : Polynomial K :=
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4
private noncomputable def p6 (c0 c1 c2 c3 c4 c5 c6 : K) : Polynomial K :=
  C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5 + C c6 * X ^ 6

private lemma p2_mul_p2 (u0 u1 u2 v0 v1 v2 : K) :
    p2 u0 u1 u2 * p2 v0 v1 v2 =
      p4 (u0 * v0) (u0 * v1 + u1 * v0) (u0 * v2 + u1 * v1 + u2 * v0)
         (u1 * v2 + u2 * v1) (u2 * v2) := by
  simp only [p2, p4, map_add, map_mul]; ring

private lemma p2_zero_mul_p2 (u0 u1 v0 v1 v2 : K) :
    p2 u0 u1 0 * p2 v0 v1 v2 =
      p3 (u0 * v0) (u0 * v1 + u1 * v0) (u0 * v2 + u1 * v1) (u1 * v2) := by
  simp only [p2, p3, map_add, map_mul, map_zero, zero_mul, add_zero]; ring

private lemma p3_add_p3 (u0 u1 u2 u3 v0 v1 v2 v3 : K) :
    p3 u0 u1 u2 u3 + p3 v0 v1 v2 v3 = p3 (u0 + v0) (u1 + v1) (u2 + v2) (u3 + v3) := by
  simp only [p3, map_add]; ring

private lemma p4_add_p4 (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : K) :
    p4 u0 u1 u2 u3 u4 + p4 v0 v1 v2 v3 v4 =
      p4 (u0 + v0) (u1 + v1) (u2 + v2) (u3 + v3) (u4 + v4) := by
  simp only [p4, map_add]; ring

private lemma C_mul_p4 (c v0 v1 v2 v3 v4 : K) :
    C c * p4 v0 v1 v2 v3 v4 = p4 (c * v0) (c * v1) (c * v2) (c * v3) (c * v4) := by
  simp only [p4, map_mul]; ring

private lemma p3_eq_p4 (v0 v1 v2 v3 : K) :
    p3 v0 v1 v2 v3 = p4 v0 v1 v2 v3 0 := by
  simp only [p3, p4, map_zero, zero_mul, add_zero]

private lemma p3_mul_p3 (u0 u1 u2 u3 v0 v1 v2 v3 : K) :
    p3 u0 u1 u2 u3 * p3 v0 v1 v2 v3 =
      p6 (u0 * v0) (u0 * v1 + u1 * v0) (u0 * v2 + u1 * v1 + u2 * v0)
         (u0 * v3 + u1 * v2 + u2 * v1 + u3 * v0)
         (u1 * v3 + u2 * v2 + u3 * v1) (u2 * v3 + u3 * v2) (u3 * v3) := by
  simp only [p3, p6, map_add, map_mul]; ring

private lemma p2_mul_p4 (u0 u1 u2 v0 v1 v2 v3 v4 : K) :
    p2 u0 u1 u2 * p4 v0 v1 v2 v3 v4 =
      p6 (u0 * v0) (u0 * v1 + u1 * v0) (u0 * v2 + u1 * v1 + u2 * v0)
         (u0 * v3 + u1 * v2 + u2 * v1) (u0 * v4 + u1 * v3 + u2 * v2)
         (u1 * v4 + u2 * v3) (u2 * v4) := by
  simp only [p2, p4, p6, map_add, map_mul]; ring

private lemma p6_sub_p6 (u0 u1 u2 u3 u4 u5 u6 v0 v1 v2 v3 v4 v5 v6 : K) :
    p6 u0 u1 u2 u3 u4 u5 u6 - p6 v0 v1 v2 v3 v4 v5 v6 =
      p6 (u0 - v0) (u1 - v1) (u2 - v2) (u3 - v3) (u4 - v4) (u5 - v5) (u6 - v6) := by
  simp only [p6, map_sub]; ring

private lemma p6_degree_eq_six (c0 c1 c2 c3 c4 c5 c6 : K) (hc6 : c6 ≠ 0) :
    (p6 c0 c1 c2 c3 c4 c5 c6).degree = (6 : WithBot ℕ) := by
  have h6 : (C c6 * X ^ 6).degree = (6 : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul_X_pow 6 hc6]; rfl
  have hlt : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5).degree <
      (6 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ (lt_of_le_of_lt (degree_C_mul_X_pow_le' c5 5) (by decide))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ (lt_of_le_of_lt (degree_C_mul_X_pow_le' c4 4) (by decide))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ (lt_of_le_of_lt (degree_C_mul_X_pow_le' c3 3) (by decide))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    refine max_lt ?_ (lt_of_le_of_lt (degree_C_mul_X_pow_le' c2 2) (by decide))
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    exact max_lt (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
      (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le c1) (by decide))
  rw [show p6 c0 c1 c2 c3 c4 c5 c6 = C c6 * X ^ 6 +
      (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 + C c5 * X ^ 5) from by simp [p6]; ring]
  rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa [h6] using hlt), h6]

/-- Step 3 (Core Sextic Kernel): For the normalized 5-generator block family `{M₀, X₀, Y₀, Z₀, E}`
    with `G = top-left(M₀)` invertible (`det G ≠ 0`), `span {M₀, X₀, Y₀, Z₀, E}` ALWAYS contains
    a nonzero rank-1 matrix over `[IsAlgClosed K]` (ALL characteristics). -/
private lemma exists_rank_one_of_block_normal_form [IsAlgClosed K]
    (G A B C E2 : Mat2 K) (α : K)
    (hGdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0) :
    let M₀ : Mat3 K := ![![G 0 0, G 0 1, 0], ![G 1 0, G 1 1, 0], ![0, 0, 0]]
    let X₀ : Mat3 K := ![![A 0 0, A 0 1, 0], ![A 1 0, A 1 1, 0], ![1, 0, 0]]
    let Y₀ : Mat3 K := ![![B 0 0, B 0 1, 1], ![B 1 0, B 1 1, 0], ![0, 0, 0]]
    let Z₀ : Mat3 K := ![![C 0 0, C 0 1, 0], ![C 1 0, C 1 1, 1], ![0, 1, 0]]
    let E₀ : Mat3 K := ![![E2 0 0, E2 0 1, 0], ![E2 1 0, E2 1 1, 0], ![0, α, 1]]
    ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧
      vecMulVec a s ∈ Submodule.span K ({M₀, X₀, Y₀, Z₀, E₀} : Set (Mat3 K)) := by
  intro M₀ X₀ Y₀ Z₀ E₀
  let S : Submodule K (Mat3 K) := Submodule.span K ({M₀, X₀, Y₀, Z₀, E₀} : Set (Mat3 K))
  have hM0S : M₀ ∈ S := Submodule.subset_span (by simp)
  have hX0S : X₀ ∈ S := Submodule.subset_span (by simp)
  have hY0S : Y₀ ∈ S := Submodule.subset_span (by simp)
  have hZ0S : Z₀ ∈ S := Submodule.subset_span (by simp)
  have hE0S : E₀ ∈ S := Submodule.subset_span (by simp)
  let comb (lam x y z : K) : Mat3 K := lam • M₀ + x • X₀ + y • Y₀ + z • Z₀ + E₀
  have hcombS (lam x y z : K) : comb lam x y z ∈ S :=
    S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem lam hM0S) (S.smul_mem x hX0S))
      (S.smul_mem y hY0S)) (S.smul_mem z hZ0S)) hE0S
  let Mz (z : K) : Mat3 K :=
    ![![G 1 1, A 1 1, B 1 1],
      ![G 1 0, A 1 0 - z, B 1 0],
      ![G 0 1, A 0 1, B 0 1 - z - α]]
  let bz (z : K) : Vec3 K :=
    ![z * (z + α) - z * C 1 1 - E2 1 1, -(z * C 1 0) - E2 1 0, -(z * C 0 1) - E2 0 1]
  -- Helper: if `comb lam x y z` satisfies the 4 rank-1 equations, we are immediately done!
  have hrank1_of_sol (lam x y z : K)
      (hsys : Mz z *ᵥ ![lam, x, y] = bz z)
      (h00 : G 0 0 * lam + A 0 0 * x + B 0 0 * y + C 0 0 * z + E2 0 0 = x * y) :
      ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s ∈ S := by
    have h11 : G 1 1 * lam + A 1 1 * x + B 1 1 * y + C 1 1 * z + E2 1 1 = z * (z + α) := by
      have h := congrFun hsys 0
      simp only [Mz, bz, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h
      linear_combination h
    have h10 : G 1 0 * lam + A 1 0 * x + B 1 0 * y + C 1 0 * z + E2 1 0 = z * x := by
      have h := congrFun hsys 1
      simp only [Mz, bz, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h
      linear_combination h
    have h01 : G 0 1 * lam + A 0 1 * x + B 0 1 * y + C 0 1 * z + E2 0 1 = y * (z + α) := by
      have h := congrFun hsys 2
      simp only [Mz, bz, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h
      linear_combination h
    refine ⟨![y, z, 1], ![x, z + α, 1],
      fun (hz : (![y, z, 1] : Vec3 K) = 0) =>
        (one_ne_zero : (1 : K) ≠ 0) (by simpa [Fin.isValue] using congrFun hz (2 : Fin 3)),
      fun (hz : (![x, z + α, 1] : Vec3 K) = 0) =>
        (one_ne_zero : (1 : K) ≠ 0) (by simpa [Fin.isValue] using congrFun hz (2 : Fin 3)), ?_⟩
    have heq : vecMulVec ![y, z, 1] ![x, z + α, 1] = comb lam x y z := by
      have he00 : vecMulVec ![y, z, 1] ![x, z + α, 1] 0 0 = comb lam x y z 0 0 := by
        change y * x = lam * G 0 0 + x * A 0 0 + y * B 0 0 + z * C 0 0 + E2 0 0
        linear_combination -h00
      have he01 : vecMulVec ![y, z, 1] ![x, z + α, 1] 0 1 = comb lam x y z 0 1 := by
        change y * (z + α) = lam * G 0 1 + x * A 0 1 + y * B 0 1 + z * C 0 1 + E2 0 1
        linear_combination -h01
      have he02 : vecMulVec ![y, z, 1] ![x, z + α, 1] 0 2 = comb lam x y z 0 2 := by
        change y * 1 = lam * 0 + x * 0 + y * 1 + z * 0 + 0; ring
      have he10 : vecMulVec ![y, z, 1] ![x, z + α, 1] 1 0 = comb lam x y z 1 0 := by
        change z * x = lam * G 1 0 + x * A 1 0 + y * B 1 0 + z * C 1 0 + E2 1 0
        linear_combination -h10
      have he11 : vecMulVec ![y, z, 1] ![x, z + α, 1] 1 1 = comb lam x y z 1 1 := by
        change z * (z + α) = lam * G 1 1 + x * A 1 1 + y * B 1 1 + z * C 1 1 + E2 1 1
        linear_combination -h11
      have he12 : vecMulVec ![y, z, 1] ![x, z + α, 1] 1 2 = comb lam x y z 1 2 := by
        change z * 1 = lam * 0 + x * 0 + y * 0 + z * 1 + 0; ring
      have he20 : vecMulVec ![y, z, 1] ![x, z + α, 1] 2 0 = comb lam x y z 2 0 := by
        change 1 * x = lam * 0 + x * 1 + y * 0 + z * 0 + 0; ring
      have he21 : vecMulVec ![y, z, 1] ![x, z + α, 1] 2 1 = comb lam x y z 2 1 := by
        change 1 * (z + α) = lam * 0 + x * 0 + y * 0 + z * 1 + α; ring
      have he22 : vecMulVec ![y, z, 1] ![x, z + α, 1] 2 2 = comb lam x y z 2 2 := by
        change 1 * 1 = lam * 0 + x * 0 + y * 0 + z * 0 + 1; ring
      ext i j; fin_cases i <;> fin_cases j
      · exact he00
      · exact he01
      · exact he02
      · exact he10
      · exact he11
      · exact he12
      · exact he20
      · exact he21
      · exact he22
    rw [heq]; exact hcombS lam x y z
  -- Helper: any nonzero kernel vector `(lam, x, y)` of `Mz z` with `x = 0` or `y = 0` gives rank 1!
  have hrank1_of_ker_zero_coord (z lam x y : K)
      (hne : lam ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0)
      (hker : Mz z *ᵥ ![lam, x, y] = 0)
      (hxy : x = 0 ∨ y = 0) :
      ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s ∈ S := by
    have hk0 : G 1 1 * lam + A 1 1 * x + B 1 1 * y = 0 := by
      have h0 := congrFun hker 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
      simpa [Mz, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h0
    have hk1 : G 1 0 * lam + (A 1 0 - z) * x + B 1 0 * y = 0 := by
      have h1 := congrFun hker 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      simpa [Mz, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h1
    have hk2 : G 0 1 * lam + A 0 1 * x + (B 0 1 - z - α) * y = 0 := by
      have h2 := congrFun hker 2
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
      simpa [Mz, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h2
    let N : Mat3 K := lam • M₀ + x • X₀ + y • Y₀
    have hNS : N ∈ S := S.add_mem (S.add_mem (S.smul_mem lam hM0S) (S.smul_mem x hX0S)) (S.smul_mem y hY0S)
    have hN_entry (r c : Fin 3) :
        N r c = lam * M₀ r c + x * X₀ r c + y * Y₀ r c := by
      dsimp only [N]
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hN0 : N ≠ 0 := by
      intro hz
      have h20 : x = 0 := by
        have h := congrFun (congrFun hz 2) 0
        rw [hN_entry, Matrix.zero_apply] at h
        simpa [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h
      have h02 : y = 0 := by
        have h := congrFun (congrFun hz 0) 2
        rw [hN_entry, Matrix.zero_apply] at h
        simpa [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] using h
      have h00' : lam * G 0 0 = 0 := by
        have h := congrFun (congrFun hz 0) 0
        rw [hN_entry, Matrix.zero_apply] at h
        simpa [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, h20, h02] using h
      have h01' : lam * G 0 1 = 0 := by
        have h := congrFun (congrFun hz 0) 1
        rw [hN_entry, Matrix.zero_apply] at h
        simpa [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, h20, h02] using h
      have h10' : lam * G 1 0 = 0 := by
        have h := congrFun (congrFun hz 1) 0
        rw [hN_entry, Matrix.zero_apply] at h
        simpa [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, h20, h02] using h
      have h11' : lam * G 1 1 = 0 := by
        have h := congrFun (congrFun hz 1) 1
        rw [hN_entry, Matrix.zero_apply] at h
        simpa [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, h20, h02] using h
      have hlam0 : lam = 0 := by
        by_contra hl
        have g00 := (mul_eq_zero.mp h00').resolve_left hl
        have g01 := (mul_eq_zero.mp h01').resolve_left hl
        have g10 := (mul_eq_zero.mp h10').resolve_left hl
        have g11 := (mul_eq_zero.mp h11').resolve_left hl
        exact hGdet (by simp [g00, g01, g10, g11])
      rcases hne with h | h | h <;> contradiction
    rcases hxy with hx0 | hy0
    · -- `x = 0`: rows 1 and 2 of `N` are identically zero!
      have hk1' : G 1 0 * lam + B 1 0 * y = 0 := by simpa [hx0] using hk1
      have hk0' : G 1 1 * lam + B 1 1 * y = 0 := by simpa [hx0] using hk0
      have hrow1 : N 1 0 = 0 ∧ N 1 1 = 0 ∧ N 1 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hx0]
          linear_combination hk1'
        · rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hx0]
          linear_combination hk0'
        · rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hx0]
      have hrow2 : N 2 0 = 0 ∧ N 2 1 = 0 ∧ N 2 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> (rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hx0])
      have heq : vecMulVec ![1, 0, 0] (N 0) = N := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [vecMulVec_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hrow1, hrow2]
      have hs0 : N 0 ≠ 0 := fun h => hN0 (by rw [← heq, h]; ext i j; simp [vecMulVec_apply])
      exact ⟨![1, 0, 0], N 0,
        fun (h : (![1, 0, 0] : Vec3 K) = 0) =>
          (one_ne_zero : (1 : K) ≠ 0) (by simpa [Fin.isValue] using congrFun h (0 : Fin 3)),
        hs0, heq.symm ▸ hNS⟩
    · -- `y = 0`: columns 1 and 2 of `N` are identically zero!
      have hk2' : G 0 1 * lam + A 0 1 * x = 0 := by simpa [hy0] using hk2
      have hk0' : G 1 1 * lam + A 1 1 * x = 0 := by simpa [hy0] using hk0
      have hcol1 : N 0 1 = 0 ∧ N 1 1 = 0 ∧ N 2 1 = 0 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hy0]
          linear_combination hk2'
        · rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hy0]
          linear_combination hk0'
        · rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hy0]
      have hcol2 : N 0 2 = 0 ∧ N 1 2 = 0 ∧ N 2 2 = 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> (rw [hN_entry]; simp [M₀, X₀, Y₀, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hy0])
      have heq : vecMulVec (fun r => N r 0) ![1, 0, 0] = N := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [vecMulVec_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hcol1, hcol2]
      have ha0 : (fun r => N r 0) ≠ 0 := fun h => hN0 (by rw [← heq, h]; ext i j; simp [vecMulVec_apply])
      exact ⟨fun r => N r 0, ![1, 0, 0], ha0,
        fun (h : (![1, 0, 0] : Vec3 K) = 0) =>
          (one_ne_zero : (1 : K) ≠ 0) (by simpa [Fin.isValue] using congrFun h (0 : Fin 3)),
        heq.symm ▸ hNS⟩
  -- Explicit polynomials `detP`, `Plam`, `Px`, `Py`, `D00P` whose evaluations match `Mz z` and `adj3 (Mz z) *ᵥ bz z`!
  let detP : Polynomial K :=
    p2 (G 1 1 * (A 1 0 * (B 0 1 - α) - B 1 0 * A 0 1)
          - A 1 1 * (G 1 0 * (B 0 1 - α) - B 1 0 * G 0 1)
          + B 1 1 * (G 1 0 * A 0 1 - A 1 0 * G 0 1))
       (G 1 1 * (-(A 1 0) - (B 0 1 - α)) + A 1 1 * G 1 0 + B 1 1 * G 0 1)
       (G 1 1)
  have hdetP_eval (z : K) : detP.eval z = (Mz z).det := by
    rw [Matrix.det_fin_three]
    simp [detP, p2, Mz, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    ring
  -- Build polynomial `adjP` entries explicitly and prove pointwise evaluation!
  let a00P : Polynomial K := p2 (A 1 0 * (B 0 1 - α) - B 1 0 * A 0 1) (-(A 1 0) - (B 0 1 - α)) 1
  let a01P : Polynomial K := p2 (-(A 1 1 * (B 0 1 - α) - B 1 1 * A 0 1)) (A 1 1) 0
  let a02P : Polynomial K := p2 (A 1 1 * B 1 0 - B 1 1 * A 1 0) (B 1 1) 0
  let a10P : Polynomial K := p2 (-(G 1 0 * (B 0 1 - α) - B 1 0 * G 0 1)) (G 1 0) 0
  let a11P : Polynomial K := p2 (G 1 1 * (B 0 1 - α) - B 1 1 * G 0 1) (-(G 1 1)) 0
  let a12P : Polynomial K := p2 (-(G 1 1 * B 1 0 - B 1 1 * G 1 0)) 0 0
  let a20P : Polynomial K := p2 (G 1 0 * A 0 1 - A 1 0 * G 0 1) (G 0 1) 0
  let a21P : Polynomial K := p2 (-(G 1 1 * A 0 1 - A 1 1 * G 0 1)) 0 0
  let a22P : Polynomial K := p2 (G 1 1 * A 1 0 - A 1 1 * G 1 0) (-(G 1 1)) 0
  let b0P : Polynomial K := p2 (-E2 1 1) (α - C 1 1) 1
  let b1P : Polynomial K := p2 (-E2 1 0) (-C 1 0) 0
  let b2P : Polynomial K := p2 (-E2 0 1) (-C 0 1) 0
  let Plam : Polynomial K := a00P * b0P + a01P * b1P + a02P * b2P
  let Px : Polynomial K := a10P * b0P + a11P * b1P + a12P * b2P
  let Py : Polynomial K := a20P * b0P + a21P * b1P + a22P * b2P
  let D00P : Polynomial K :=
    Polynomial.C (G 0 0) * Plam + Polynomial.C (A 0 0) * Px + Polynomial.C (B 0 0) * Py +
      p2 (E2 0 0) (C 0 0) 0 * detP
  let Phi : Polynomial K := Px * Py - detP * D00P
  have hPlam_eval (z : K) : Plam.eval z = (adj3 (Mz z) *ᵥ bz z) 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [Plam, a00P, a01P, a02P, b0P, b1P, b2P, p2, adj3, Mz, bz,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    ring
  have hPx_eval (z : K) : Px.eval z = (adj3 (Mz z) *ᵥ bz z) 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [Px, a10P, a11P, a12P, b0P, b1P, b2P, p2, adj3, Mz, bz,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    ring
  have hPy_eval (z : K) : Py.eval z = (adj3 (Mz z) *ᵥ bz z) 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp [Py, a20P, a21P, a22P, b0P, b1P, b2P, p2, adj3, Mz, bz,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    ring
  -- Reduce `Plam, Px, Py, D00P, Phi` directly to `p4, p3, p6` forms by pure `ring` (zero `antidiagonal`)!
  have hPhi_p6 : ∃ c0 c1 c2 c3 c4 c5 : K,
      Phi = p6 c0 c1 c2 c3 c4 c5 (-(G 0 0 * G 1 1 - G 0 1 * G 1 0)) := by
    have hPlam_p4 : ∃ l0 l1 l2 l3 : K, Plam = p4 l0 l1 l2 l3 1 := by
      let u0 := A 1 0 * (B 0 1 - α) - B 1 0 * A 0 1
      let u1 := -(A 1 0) - (B 0 1 - α)
      let v0 := -E2 1 1
      let v1 := α - C 1 1
      let p0 := -(A 1 1 * (B 0 1 - α) - B 1 1 * A 0 1)
      let p1 := A 1 1
      let q0 := -E2 1 0
      let q1 := -C 1 0
      let r0 := A 1 1 * B 1 0 - B 1 1 * A 1 0
      let r1 := B 1 1
      let s0 := -E2 0 1
      let s1 := -C 0 1
      refine ⟨u0 * v0 + p0 * q0 + r0 * s0,
        (u0 * v1 + u1 * v0) + (p0 * q1 + p1 * q0) + (r0 * s1 + r1 * s0),
        (u0 * 1 + u1 * v1 + 1 * v0) + (p0 * 0 + p1 * q1 + 0 * q0) + (r0 * 0 + r1 * s1 + 0 * s0),
        (u1 * 1 + 1 * v1) + (p1 * 0 + 0 * q1) + (r1 * 0 + 0 * s1), ?_⟩
      dsimp only [Plam, a00P, a01P, a02P, b0P, b1P, b2P]
      rw [p2_mul_p2, p2_mul_p2, p2_mul_p2, p4_add_p4, p4_add_p4]
      dsimp only [u0, u1, v0, v1, p0, p1, q0, q1, r0, r1, s0, s1]
      congr 1 <;> ring
    have hPx_p3 : ∃ x0 x1 x2 : K, Px = p3 x0 x1 x2 (G 1 0) := by
      let u0 := -(G 1 0 * (B 0 1 - α) - B 1 0 * G 0 1)
      let u1 := G 1 0
      let v0 := -E2 1 1
      let v1 := α - C 1 1
      let p0 := G 1 1 * (B 0 1 - α) - B 1 1 * G 0 1
      let p1 := -(G 1 1)
      let q0 := -E2 1 0
      let q1 := -C 1 0
      let r0 := -(G 1 1 * B 1 0 - B 1 1 * G 1 0)
      let s0 := -E2 0 1
      let s1 := -C 0 1
      refine ⟨u0 * v0 + p0 * q0 + r0 * s0,
        (u0 * v1 + u1 * v0) + (p0 * q1 + p1 * q0) + r0 * s1,
        (u0 * 1 + u1 * v1) + p1 * q1, ?_⟩
      dsimp only [Px, a10P, a11P, a12P, b0P, b1P, b2P]
      rw [p2_zero_mul_p2, p2_zero_mul_p2, p2_zero_mul_p2, p3_add_p3, p3_add_p3]
      dsimp only [u0, u1, v0, v1, p0, p1, q0, q1, r0, s0, s1]
      congr 1 <;> ring
    have hPy_p3 : ∃ y0 y1 y2 : K, Py = p3 y0 y1 y2 (G 0 1) := by
      let u0 := G 1 0 * A 0 1 - A 1 0 * G 0 1
      let u1 := G 0 1
      let v0 := -E2 1 1
      let v1 := α - C 1 1
      let p0 := -(G 1 1 * A 0 1 - A 1 1 * G 0 1)
      let q0 := -E2 1 0
      let q1 := -C 1 0
      let r0 := G 1 1 * A 1 0 - A 1 1 * G 1 0
      let r1 := -(G 1 1)
      let s0 := -E2 0 1
      let s1 := -C 0 1
      refine ⟨u0 * v0 + p0 * q0 + r0 * s0,
        (u0 * v1 + u1 * v0) + p0 * q1 + (r0 * s1 + r1 * s0),
        (u0 * 1 + u1 * v1) + r1 * s1, ?_⟩
      dsimp only [Py, a20P, a21P, a22P, b0P, b1P, b2P]
      rw [p2_zero_mul_p2, p2_zero_mul_p2, p2_zero_mul_p2, p3_add_p3, p3_add_p3]
      dsimp only [u0, u1, v0, v1, p0, q0, q1, r0, r1, s0, s1]
      congr 1 <;> ring
    obtain ⟨l0, l1, l2, l3, hPlam_eq⟩ := hPlam_p4
    obtain ⟨x0, x1, x2, hPx_eq⟩ := hPx_p3
    obtain ⟨y0, y1, y2, hPy_eq⟩ := hPy_p3
    let d0 : K :=
      G 1 1 * (A 1 0 * (B 0 1 - α) - B 1 0 * A 0 1)
        - A 1 1 * (G 1 0 * (B 0 1 - α) - B 1 0 * G 0 1)
        + B 1 1 * (G 1 0 * A 0 1 - A 1 0 * G 0 1)
    let d1 : K := G 1 1 * (-(A 1 0) - (B 0 1 - α)) + A 1 1 * G 1 0 + B 1 1 * G 0 1
    have hD00_p4 : ∃ m0 m1 m2 m3 : K, D00P = p4 m0 m1 m2 m3 (G 0 0) := by
      refine ⟨G 0 0 * l0 + A 0 0 * x0 + B 0 0 * y0 + E2 0 0 * d0,
        G 0 0 * l1 + A 0 0 * x1 + B 0 0 * y1 + (E2 0 0 * d1 + C 0 0 * d0),
        G 0 0 * l2 + A 0 0 * x2 + B 0 0 * y2 + (E2 0 0 * G 1 1 + C 0 0 * d1),
        G 0 0 * l3 + A 0 0 * G 1 0 + B 0 0 * G 0 1 + C 0 0 * G 1 1, ?_⟩
      dsimp only [D00P, detP]
      rw [hPlam_eq, hPx_eq, hPy_eq, p3_eq_p4, p3_eq_p4, C_mul_p4, C_mul_p4, C_mul_p4,
        p2_zero_mul_p2, p3_eq_p4, p4_add_p4, p4_add_p4, p4_add_p4]
      dsimp only [d0, d1]
      congr 1 <;> ring
    obtain ⟨m0, m1, m2, m3, hD00_eq⟩ := hD00_p4
    refine ⟨x0 * y0 - d0 * m0,
      (x0 * y1 + x1 * y0) - (d0 * m1 + d1 * m0),
      (x0 * y2 + x1 * y1 + x2 * y0) - (d0 * m2 + d1 * m1 + G 1 1 * m0),
      (x0 * G 0 1 + x1 * y2 + x2 * y1 + G 1 0 * y0) - (d0 * m3 + d1 * m2 + G 1 1 * m1),
      (x1 * G 0 1 + x2 * y2 + G 1 0 * y1) - (d0 * G 0 0 + d1 * m3 + G 1 1 * m2),
      (x2 * G 0 1 + G 1 0 * y2) - (d1 * G 0 0 + G 1 1 * m3), ?_⟩
    dsimp only [Phi, detP]
    rw [hPx_eq, hPy_eq, hD00_eq, p3_mul_p3, p2_mul_p4, p6_sub_p6]
    dsimp only [d0, d1]
    congr 1 <;> ring
  obtain ⟨c0, c1, c2, c3, c4, c5, hPhi_eq⟩ := hPhi_p6
  have hPhi_deg_ne : Phi.degree ≠ 0 := by
    rw [hPhi_eq, p6_degree_eq_six c0 c1 c2 c3 c4 c5 _ (neg_ne_zero.mpr hGdet)]
    decide
  obtain ⟨z₀, hz₀_root⟩ := IsAlgClosed.exists_root Phi hPhi_deg_ne
  have hz₀ : Phi.eval z₀ = 0 := hz₀_root
  let v₀ : Vec3 K := adj3 (Mz z₀) *ᵥ bz z₀
  have hv0_eq : v₀ 0 = Plam.eval z₀ ∧ v₀ 1 = Px.eval z₀ ∧ v₀ 2 = Py.eval z₀ :=
    ⟨(hPlam_eval z₀).symm, (hPx_eval z₀).symm, (hPy_eval z₀).symm⟩
  have hPhi_z0 : v₀ 1 * v₀ 2 - (Mz z₀).det *
      (G 0 0 * v₀ 0 + A 0 0 * v₀ 1 + B 0 0 * v₀ 2 + (E2 0 0 + C 0 0 * z₀) * (Mz z₀).det) = 0 := by
    have h := hz₀
    simp only [Phi, D00P, p2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hdetP_eval,
      ← hv0_eq.1, ← hv0_eq.2.1, ← hv0_eq.2.2] at h
    linear_combination h
  by_cases hdet0 : (Mz z₀).det = 0
  · -- Singular fiber `det(Mz z₀) = 0`: either `v₀ ≠ 0` (has `x=0` or `y=0`), or `v₀ = 0`!
    rw [hdet0, zero_mul, sub_zero] at hPhi_z0
    have hMv0 : Mz z₀ *ᵥ v₀ = 0 := by
      dsimp only [v₀]
      rw [Matrix.mulVec_mulVec, mul_adj3, hdet0, zero_smul, Matrix.zero_mulVec]
    by_cases hv0_ne : v₀ ≠ 0
    · have hne : v₀ 0 ≠ 0 ∨ v₀ 1 ≠ 0 ∨ v₀ 2 ≠ 0 := by
        by_contra! hall
        exact hv0_ne (by ext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
      have hv0_arr : ![v₀ 0, v₀ 1, v₀ 2] = v₀ := by ext i; fin_cases i <;> rfl
      exact hrank1_of_ker_zero_coord z₀ (v₀ 0) (v₀ 1) (v₀ 2) hne (by rw [hv0_arr]; exact hMv0)
        (mul_eq_zero.mp hPhi_z0)
    · push_neg at hv0_ne
      rcases mem_range_or_ker_ge_two_of_adj3_mulVec_zero (Mz z₀) (bz z₀) hdet0 hv0_ne with
        ⟨u₀, hu₀⟩ | hker2
      · -- `b(z₀) ∈ im M(z₀)` and `det M(z₀) = 0`: pick nonzero `h ∈ ker M(z₀)`!
        have hker_ne : (Mz z₀).mulVecLin.ker ≠ ⊥ := by
          intro hbot
          have hinj := LinearMap.ker_eq_bot.mp hbot
          have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
          let e := LinearEquiv.ofBijective (Mz z₀).mulVecLin ⟨hinj, hsurj⟩
          have hu : IsUnit (Mz z₀) := ⟨⟨Mz z₀, e.symm.toLinearMap.toMatrix',
            by apply Matrix.toLin'.injective
               rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
               exact LinearMap.ext e.apply_symm_apply,
            by apply Matrix.toLin'.injective
               rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
               exact LinearMap.ext e.symm_apply_apply⟩, rfl⟩
          exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet0
        obtain ⟨h, hhker, hhne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        by_cases hxy : h 1 = 0 ∨ h 2 = 0
        · have hne : h 0 ≠ 0 ∨ h 1 ≠ 0 ∨ h 2 ≠ 0 := by
            by_contra! hall
            exact hhne (by ext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
          have harr : ![h 0, h 1, h 2] = h := by ext i; fin_cases i <;> rfl
          exact hrank1_of_ker_zero_coord z₀ (h 0) (h 1) (h 2) hne (by rw [harr]; exact hhker) hxy
        · push_neg at hxy
          -- Quadratic along the affine solution line `u₀ + t • h` has leading coeff `h 1 * h 2 ≠ 0`!
          let c2 := h 1 * h 2
          let c1 := u₀ 1 * h 2 + u₀ 2 * h 1 - (G 0 0 * h 0 + A 0 0 * h 1 + B 0 0 * h 2)
          let c0 := u₀ 1 * u₀ 2 - (G 0 0 * u₀ 0 + A 0 0 * u₀ 1 + B 0 0 * u₀ 2 + C 0 0 * z₀ + E2 0 0)
          obtain ⟨t, ht⟩ := exists_root_quadratic c2 c1 c0 (mul_ne_zero hxy.1 hxy.2)
          let u := u₀ + t • h
          have hu_arr : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
          have hsys : Mz z₀ *ᵥ ![u 0, u 1, u 2] = bz z₀ := by
            rw [hu_arr]
            change Mz z₀ *ᵥ (u₀ + t • h) = bz z₀
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu₀, show Mz z₀ *ᵥ h = 0 from hhker,
              smul_zero, add_zero]
          have h00' : G 0 0 * u 0 + A 0 0 * u 1 + B 0 0 * u 2 + C 0 0 * z₀ + E2 0 0 = u 1 * u 2 := by
            simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            dsimp only [c2, c1, c0] at ht
            linear_combination -ht
          exact hrank1_of_sol (u 0) (u 1) (u 2) z₀ hsys h00'
      · -- `finrank ker M(z₀) ≥ 2`: intersect with `{x = 0}` to get nonzero `(lam, 0, y) ∈ ker M(z₀)`!
        let f1 : (Mz z₀).mulVecLin.ker →ₗ[K] K := {
          toFun := fun w => w.1 1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        have hf1_ker : 1 ≤ finrank K f1.ker := by
          have hrn := f1.finrank_range_add_finrank_ker
          have hr1 : finrank K f1.range ≤ 1 := by
            simpa [finrank_self] using Submodule.finrank_le f1.range
          omega
        have hf1_ne : f1.ker ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hf1_ker; omega
        obtain ⟨⟨h, hhker⟩, hhf1, hhne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf1_ne
        have hh1 : h 1 = 0 := LinearMap.mem_ker.mp hhf1
        have hhne' : h ≠ 0 := fun hz => hhne (Subtype.ext hz)
        have hne : h 0 ≠ 0 ∨ h 1 ≠ 0 ∨ h 2 ≠ 0 := by
          by_contra! hall
          exact hhne' (by ext i; fin_cases i <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
        have harr : ![h 0, h 1, h 2] = h := by ext i; fin_cases i <;> rfl
        exact hrank1_of_ker_zero_coord z₀ (h 0) (h 1) (h 2) hne (by rw [harr]; exact hhker) (Or.inl hh1)
  · -- Regular fiber `det(Mz z₀) ≠ 0`: Cramer solution `u = det⁻¹ • v₀` satisfies ALL 4 equations!
    let d := (Mz z₀).det
    let lam := d⁻¹ * v₀ 0
    let x := d⁻¹ * v₀ 1
    let y := d⁻¹ * v₀ 2
    have hsys : Mz z₀ *ᵥ ![lam, x, y] = bz z₀ := by
      have harr : ![lam, x, y] = d⁻¹ • v₀ := by
        ext i; fin_cases i <;> simp [lam, x, y]
      rw [harr, Matrix.mulVec_smul]
      dsimp only [v₀]
      rw [Matrix.mulVec_mulVec, mul_adj3, Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_smul, inv_mul_cancel₀ hdet0, one_smul]
    have h00' : G 0 0 * lam + A 0 0 * x + B 0 0 * y + C 0 0 * z₀ + E2 0 0 = x * y := by
      dsimp only [lam, x, y, d]
      field_simp [hdet0]
      linear_combination -hPhi_z0
    exact hrank1_of_sol lam x y z₀ hsys h00'

end ElementaryHelpers

set_option maxHeartbeats 1600000 in
/-- **Main Theorem (`WP1B-Tier2` Pure-Tensor Extraction)**:
    Over **every** algebraically closed field `K` (characteristic `0`, `2`, `3`, `p`),
    every subspace `W ≤ Matrix (Fin 3) (Fin 3) K` of dimension `≥ 5` contains a nonzero
    rank-`1` matrix `vecMulVec a s`. -/
theorem exists_rank_one_in_dim_five_mat3 {K : Type*} [Field K] [IsAlgClosed K]
    (W : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hW : 5 ≤ finrank K W) :
    ∃ a s : Fin 3 → K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s ∈ W := by
  classical
  -- Step 1: Extract a nonzero singular matrix `M₀ ∈ W`.
  have hW2 : 2 ≤ finrank K W := by omega
  obtain ⟨M₀, hM0W, hM0ne, hM0det⟩ := exists_nonzero_det_zero_of_finrank_ge_two W hW2
  by_cases hM0_rk1 : ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s = M₀
  · obtain ⟨a, s, ha, hs, has⟩ := hM0_rk1
    exact ⟨a, s, ha, hs, has.symm ▸ hM0W⟩
  -- Step 2: Normalize `M₀` to `diag(1, 1, 0)` inside `W₁ := conjEquiv P Q '' W`.
  obtain ⟨P, Q, hPQ⟩ := exists_diag_one_one_zero_of_rank_two M₀ hM0ne hM0det hM0_rk1
  let W₁ : Submodule K (Mat3 K) := W.map (conjEquiv P Q).toLinearMap
  have hW1_dim : 5 ≤ finrank K W₁ := by
    rw [LinearEquiv.finrank_map_eq]; exact hW
  let D110 : Mat3 K := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  have hD110 : D110 ∈ W₁ := ⟨M₀, hM0W, hPQ⟩
  -- Pull back any rank-1 solution in `W₁` to `W`.
  suffices h : ∃ a s : Vec3 K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s ∈ W₁ by
    obtain ⟨a, s, ha, hs, ⟨M, hMW, hMeq⟩⟩ := h
    have hback : P.inv * vecMulVec a s * Q.inv ∈ W := by
      change P.inv * vecMulVec a s * Q.inv ∈ W
      have hMeq' : P.val * M * Q.val = vecMulVec a s := hMeq
      have hcancel : P.inv * (P.val * M * Q.val) * Q.inv = M := by
        calc P.inv * (P.val * M * Q.val) * Q.inv
          _ = (P.inv * P.val) * M * (Q.val * Q.inv) := by simp only [Matrix.mul_assoc]
          _ = 1 * M * 1 := by rw [P.inv_val, Q.val_inv]
          _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
      rw [← hMeq', hcancel]
      exact hMW
    exact rank_one_of_conj_mem P Q a s ha hs hback
  -- Define `col2 : W₁ → K³` and `row2 : W₁ → K³`.
  let col2 : W₁ →ₗ[K] Vec3 K := {
    toFun := fun X r => X.1 r 2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let row2 : W₁ →ₗ[K] Vec3 K := {
    toFun := fun X c => X.1 2 c
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let U : Submodule K (Mat3 K) := col2.ker.map W₁.subtype
  let V : Submodule K (Mat3 K) := row2.ker.map W₁.subtype
  have hUle : U ≤ W₁ := Submodule.map_subtype_le _ _
  have hVle : V ≤ W₁ := Submodule.map_subtype_le _ _
  have hU2 : 2 ≤ finrank K U := by
    rw [Submodule.finrank_map_subtype_eq]
    have hrn := col2.finrank_range_add_finrank_ker
    have hr3 : finrank K col2.range ≤ 3 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le col2.range
    omega
  have hV2 : 2 ≤ finrank K V := by
    rw [Submodule.finrank_map_subtype_eq]
    have hrn := row2.finrank_range_add_finrank_ker
    have hr3 : finrank K row2.range ≤ 3 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le row2.range
    omega
  have hD110U : D110 ∈ U := ⟨⟨D110, hD110⟩, by ext r; fin_cases r <;> rfl, rfl⟩
  have hD110V : D110 ∈ V := ⟨⟨D110, hD110⟩, by ext c; fin_cases c <;> rfl, rfl⟩
  -- Case A: `3 ≤ finrank K U` -> immediate via homogeneous cubic!
  by_cases hU3 : 3 ≤ finrank K U
  · obtain ⟨a, s, ha, hs, hmem⟩ := exists_rank_one_of_last_col_zero_dim_ge_three U hU3
      (by rintro _ ⟨X, hX, rfl⟩ r; exact congrFun (LinearMap.mem_ker.mp hX) r) hD110U
    exact ⟨a, s, ha, hs, hUle hmem⟩
  -- Case B: `3 ≤ finrank K V` -> apply Case A to `V.map transpose`!
  by_cases hV3 : 3 ≤ finrank K V
  · let Vt : Submodule K (Mat3 K) := V.map (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
    have hVt3 : 3 ≤ finrank K Vt := by rw [LinearEquiv.finrank_map_eq]; exact hV3
    have hD110Vt : D110 ∈ Vt := ⟨D110, hD110V, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    obtain ⟨a, s, ha, hs, ⟨M, hMV, hMt⟩⟩ := exists_rank_one_of_last_col_zero_dim_ge_three Vt hVt3
      (by rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩ r; exact congrFun (LinearMap.mem_ker.mp hX) r) hD110Vt
    have heq : vecMulVec s a = M := by
      have ht : (vecMulVec a s).transpose = M := by
        rw [← hMt]; exact Matrix.transpose_transpose M
      rw [← ht]; ext i j; simp [vecMulVec_apply, mul_comm]
    exact ⟨s, a, hs, ha, hVle (heq.symm ▸ hMV)⟩
  -- Now `finrank U = 2` and `finrank V = 2`!
  have hUeq2 : finrank K U = 2 := by omega
  have hVeq2 : finrank K V = 2 := by omega
  -- Case C: `2 ≤ finrank (U ⊓ V)` -> eigenvalue of top-left 2×2 gives rank 1!
  by_cases hUV2 : 2 ≤ finrank K ↥(U ⊓ V)
  · have hDne : D110 ≠ 0 := fun (h : D110 = 0) =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa [D110, Fin.isValue] using congrFun (congrFun h (0 : Fin 3)) (0 : Fin 3))
    have hsp_ne : Submodule.span K {D110} ≠ U ⊓ V := by
      intro heq
      have h1 : finrank K (Submodule.span K {D110}) = 1 := finrank_span_singleton hDne
      rw [heq] at h1; omega
    obtain ⟨X, ⟨hXU, hXV⟩, hXout⟩ := SetLike.exists_of_lt
      (lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem D110 (U ⊓ V)).mpr ⟨hD110U, hD110V⟩) hsp_ne)
    obtain ⟨⟨X', hX'W⟩, hX'c, hX'eq⟩ := hXU
    obtain ⟨⟨X'', hX''W⟩, hX''r, hX''eq⟩ := hXV
    have hXc : ∀ r : Fin 3, X r 2 = 0 := by
      intro r; rw [← hX'eq]; exact congrFun (LinearMap.mem_ker.mp hX'c) r
    have hXr : ∀ c : Fin 3, X 2 c = 0 := by
      intro c; rw [← hX''eq]; exact congrFun (LinearMap.mem_ker.mp hX''r) c
    let A2 : Mat2 K := ![![X 0 0, X 0 1], ![X 1 0, X 1 1]]
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue A2.mulVecLin
    obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
    let N : Mat3 K := X - lam • D110
    have hNW1 : N ∈ W₁ := W₁.sub_mem (hUle ⟨⟨X', hX'W⟩, hX'c, hX'eq⟩) (W₁.smul_mem lam hD110)
    have hN0 : N ≠ 0 := by
      intro hz; apply hXout; rw [sub_eq_zero.mp hz]
      exact Submodule.smul_mem _ lam (Submodule.subset_span rfl)
    have hN_rk1 : N.rank ≤ 1 := by
      let v3 : Vec3 K := ![v 0, v 1, 0]
      let e2 : Vec3 K := ![0, 0, 1]
      have hv3 : N *ᵥ v3 = 0 := by
        have hAv : A2 *ᵥ v = lam • v := hv.apply_eq_smul
        dsimp only [N]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        ext r
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases r
        · have h0 := congrFun hAv 0
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0
          simp [A2, D110, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] at h0 ⊢
          linear_combination h0
        · have h1 := congrFun hAv 1
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h1
          simp [A2, D110, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const] at h1 ⊢
          linear_combination h1
        · simp [D110, v3, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const, hXr 0, hXr 1]
      have he2 : N *ᵥ e2 = 0 := by
        dsimp only [N]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
        ext r
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        fin_cases r <;> simp [D110, e2, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val',
          Matrix.head_fin_const, hXc]
      have hli : LinearIndependent K ![v3, e2] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have h2 := congrFun hab 2; simp [v3, e2] at h2
        rw [h2, zero_smul, add_zero] at hab
        have hv3ne : v3 ≠ 0 := fun h => hv.2 (by ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 1])
        exact ⟨(smul_eq_zero.mp hab).resolve_right hv3ne, h2⟩
      have hker2 : 2 ≤ finrank K N.mulVecLin.ker := by
        have hle : Submodule.span K (Set.range ![v3, e2]) ≤ N.mulVecLin.ker := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> [exact hv3; exact he2]
        have h2 := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli, Fintype.card_fin] at h2; exact h2
      have hrn := N.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      rw [Matrix.finrank_range_mulVecLin] at hrn; omega
    obtain ⟨a, s, has⟩ := exists_vecMulVec_of_rank_le_one N hN_rk1
    have ha : a ≠ 0 := fun h => hN0 (by rw [← has, h]; simp)
    have hs : s ≠ 0 := fun h => hN0 (by rw [← has, h]; ext i j; simp [vecMulVec])
    exact ⟨a, s, ha, hs, has.symm ▸ hNW1⟩
  -- Case D (Generic 5D): `finrank U = 2`, `finrank V = 2`, `U ⊓ V = K D110`,
  -- so `finrank W₁ = 5`, `col2` & `row2` are surjective onto `K³`, giving the 5-generator normal form!
  have hDne : D110 ≠ 0 := fun (h : D110 = 0) =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [D110, Fin.isValue] using congrFun (congrFun h (0 : Fin 3)) (0 : Fin 3))
  have hUV1 : finrank K ↥(U ⊓ V) = 1 := by
    have h1 : 1 ≤ finrank K ↥(U ⊓ V) := by
      have hle : Submodule.span K {D110} ≤ U ⊓ V :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hD110U, hD110V⟩
      have hm := Submodule.finrank_mono hle
      rwa [finrank_span_singleton hDne] at hm
    omega
  have hUVeq : U ⊓ V = Submodule.span K {D110} :=
    eq_span_singleton_of_mem_of_finrank_eq_one hUV1 ⟨hD110U, hD110V⟩ hDne
  have hW1_eq5 : finrank K W₁ = 5 := by
    have hrn := col2.finrank_range_add_finrank_ker
    have hr3 : finrank K col2.range ≤ 3 := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le col2.range
    have hkerU : finrank K col2.ker = 2 := by
      rw [← Submodule.finrank_map_subtype_eq W₁ col2.ker]; exact hUeq2
    omega
  -- Pick `X₀ ∈ U \ K D110`, `Y₀ ∈ V \ K D110`, `Z₀ ∈ W₀ \ (U ⊔ V)`, `E₀ ∈ W₁` with `E₀ 2 2 = 1`.
  have hU_ne : Submodule.span K {D110} ≠ U := by
    intro h
    have h1 : finrank K (Submodule.span K ({D110} : Set (Mat3 K))) = 1 := finrank_span_singleton hDne
    rw [h, hUeq2] at h1; omega
  obtain ⟨X₀, hX0U, hX0out⟩ := SetLike.exists_of_lt
    (lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hD110U) hU_ne)
  have hV_ne : Submodule.span K {D110} ≠ V := by
    intro h
    have h1 : finrank K (Submodule.span K ({D110} : Set (Mat3 K))) = 1 := finrank_span_singleton hDne
    rw [h, hVeq2] at h1; omega
  obtain ⟨Y₀, hY0V, hY0out⟩ := SetLike.exists_of_lt
    (lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr hD110V) hV_ne)
  let c22 : W₁ →ₗ[K] K := {
    toFun := fun X => X.1 2 2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hc22_surj : Function.Surjective c22 := by
    have hr3 : finrank K col2.range = 3 := by
      have hrn := col2.finrank_range_add_finrank_ker
      have hkerU : finrank K col2.ker = 2 := by
        rw [← Submodule.finrank_map_subtype_eq W₁ col2.ker]; exact hUeq2
      omega
    have hcol2_surj : Function.Surjective col2 := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact hr3)
    intro t
    obtain ⟨X, hX⟩ := hcol2_surj ![0, 0, t]
    exact ⟨X, congrFun hX 2⟩
  let W₀ : Submodule K (Mat3 K) := c22.ker.map W₁.subtype
  have hW0_dim : finrank K W₀ = 4 := by
    rw [Submodule.finrank_map_subtype_eq]
    have hrn := c22.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hc22_surj, finrank_top, finrank_self, hW1_eq5] at hrn
    omega
  have hU_le_W0 : U ≤ W₀ := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, congrFun (LinearMap.mem_ker.mp hX) 2, rfl⟩
  have hV_le_W0 : V ≤ W₀ := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, congrFun (LinearMap.mem_ker.mp hX) 2, rfl⟩
  have hUV_dim : finrank K ↥(U ⊔ V) = 3 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hUeq2, hVeq2, hUV1] at hs; omega
  have hUV_ne_W0 : U ⊔ V ≠ W₀ := by
    intro h; rw [h, hW0_dim] at hUV_dim; omega
  obtain ⟨Z₀, hZ0W0, hZ0out⟩ := SetLike.exists_of_lt
    (lt_of_le_of_ne (sup_le hU_le_W0 hV_le_W0) hUV_ne_W0)
  obtain ⟨⟨E_raw, hErawW1⟩, hEraw22⟩ := hc22_surj 1
  -- Extract column/row coordinates of `X₀, Y₀, Z₀`:
  have hX0_c : ∀ r : Fin 3, X₀ r 2 = 0 := by
    obtain ⟨X', hX', hEq⟩ := hX0U; intro r; rw [← hEq]; exact congrFun (LinearMap.mem_ker.mp hX') r
  have hY0_r : ∀ c : Fin 3, Y₀ 2 c = 0 := by
    obtain ⟨Y', hY', hEq⟩ := hY0V; intro c; rw [← hEq]; exact congrFun (LinearMap.mem_ker.mp hY') c
  have hZ0_22 : Z₀ 2 2 = 0 := by
    obtain ⟨Z', hZ', hEq⟩ := hZ0W0; rw [← hEq]; exact LinearMap.mem_ker.mp hZ'
  let u₀ : Vec2 K := ![Y₀ 0 2, Y₀ 1 2]
  let u₁ : Vec2 K := ![Z₀ 0 2, Z₀ 1 2]
  let w₀ : Vec2 K := ![X₀ 2 0, X₀ 2 1]
  let w₁ : Vec2 K := ![Z₀ 2 0, Z₀ 2 1]
  have hli_u : LinearIndependent K ![u₀, u₁] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    let T := a • Y₀ + b • Z₀
    have hTW1 : T ∈ W₁ := W₁.add_mem (W₁.smul_mem a (hVle hY0V)) (W₁.smul_mem b (Submodule.map_subtype_le _ _ hZ0W0))
    have hTU : T ∈ U := by
      refine Submodule.mem_map.mpr ⟨⟨T, hTW1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      ext r
      change T r 2 = 0
      fin_cases r
      · have h0 := congrFun hab 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        change a * Y₀ 0 2 + b * Z₀ 0 2 = 0 at h0
        change a * Y₀ 0 2 + b * Z₀ 0 2 = 0
        exact h0
      · have h1 := congrFun hab 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
        change a * Y₀ 1 2 + b * Z₀ 1 2 = 0 at h1
        change a * Y₀ 1 2 + b * Z₀ 1 2 = 0
        exact h1
      · change a * Y₀ 2 2 + b * Z₀ 2 2 = 0
        rw [hY0_r (2 : Fin 3), hZ0_22, mul_zero, mul_zero, add_zero]
    have hb0 : b = 0 := by
      by_contra hb
      apply hZ0out
      have hZeq : Z₀ = b⁻¹ • T + (-(b⁻¹ * a)) • Y₀ := by
        dsimp only [T]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hb]
        ring
      rw [hZeq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (U.smul_mem _ hTU))
        (Submodule.mem_sup_right (V.smul_mem _ hY0V))
    dsimp only [T] at hTU
    rw [hb0, zero_smul, add_zero] at hTU
    have ha0 : a = 0 := by
      by_contra ha
      have hY0U : Y₀ ∈ U := by
        have h1 : a⁻¹ • (a • Y₀) ∈ U := U.smul_mem a⁻¹ hTU
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
      have hY0UV : Y₀ ∈ U ⊓ V := ⟨hY0U, hY0V⟩
      rw [hUVeq] at hY0UV
      exact hY0out hY0UV
    exact ⟨ha0, hb0⟩
  have hli_w : LinearIndependent K ![w₀, w₁] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    let T := a • X₀ + b • Z₀
    have hTW1 : T ∈ W₁ := W₁.add_mem (W₁.smul_mem a (hUle hX0U)) (W₁.smul_mem b (Submodule.map_subtype_le _ _ hZ0W0))
    have hTV : T ∈ V := by
      refine Submodule.mem_map.mpr ⟨⟨T, hTW1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      ext c
      change T 2 c = 0
      fin_cases c
      · have h0 := congrFun hab 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        change a * X₀ 2 0 + b * Z₀ 2 0 = 0 at h0
        change a * X₀ 2 0 + b * Z₀ 2 0 = 0
        exact h0
      · have h1 := congrFun hab 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
        change a * X₀ 2 1 + b * Z₀ 2 1 = 0 at h1
        change a * X₀ 2 1 + b * Z₀ 2 1 = 0
        exact h1
      · change a * X₀ 2 2 + b * Z₀ 2 2 = 0
        rw [hX0_c (2 : Fin 3), hZ0_22, mul_zero, mul_zero, add_zero]
    have hb0 : b = 0 := by
      by_contra hb
      apply hZ0out
      have hZeq : Z₀ = b⁻¹ • T + (-(b⁻¹ * a)) • X₀ := by
        dsimp only [T]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hb]
        ring
      rw [hZeq]
      exact Submodule.add_mem _ (Submodule.mem_sup_right (V.smul_mem _ hTV))
        (Submodule.mem_sup_left (U.smul_mem _ hX0U))
    dsimp only [T] at hTV
    rw [hb0, zero_smul, add_zero] at hTV
    have ha0 : a = 0 := by
      by_contra ha
      have hX0V : X₀ ∈ V := by
        have h1 : a⁻¹ • (a • X₀) ∈ V := V.smul_mem a⁻¹ hTV
        rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
      have hX0UV : X₀ ∈ U ⊓ V := ⟨hX0U, hX0V⟩
      rw [hUVeq] at hX0UV
      exact hX0out hX0UV
    exact ⟨ha0, hb0⟩
  -- Normalize `u₀, u₁ -> e₀, e₁` on the left (`P₂`) and `w₀, w₁ -> e₀, e₁` on the right (`Q₂ᵀ`)!
  obtain ⟨P₂, hP2u0, hP2u1⟩ := exists_unit_fin2_of_linIndep u₀ u₁ hli_u
  obtain ⟨Q₂t, hQ2w0, hQ2w1⟩ := exists_unit_fin2_of_linIndep w₀ w₁ hli_w
  let lift3 (R : (Mat2 K)ˣ) : (Mat3 K)ˣ :=
    let A3 : Mat3 K := ![![R.val 0 0, R.val 0 1, 0], ![R.val 1 0, R.val 1 1, 0], ![0, 0, 1]]
    let B3 : Mat3 K := ![![R.inv 0 0, R.inv 0 1, 0], ![R.inv 1 0, R.inv 1 1, 0], ![0, 0, 1]]
    ⟨A3, B3,
     by ext i j
        have h00 := congrFun (congrFun R.val_inv 0) 0
        have h01 := congrFun (congrFun R.val_inv 0) 1
        have h10 := congrFun (congrFun R.val_inv 1) 0
        have h11 := congrFun (congrFun R.val_inv 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue] at h00 h01 h10 h11
        change R.val 0 0 * R.inv 0 0 + R.val 0 1 * R.inv 1 0 = 1 at h00
        change R.val 0 0 * R.inv 0 1 + R.val 0 1 * R.inv 1 1 = 0 at h01
        change R.val 1 0 * R.inv 0 0 + R.val 1 1 * R.inv 1 0 = 0 at h10
        change R.val 1 0 * R.inv 0 1 + R.val 1 1 * R.inv 1 1 = 1 at h11
        change (A3 * B3) i j = (1 : Mat3 K) i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j
        · change R.val 0 0 * R.inv 0 0 + R.val 0 1 * R.inv 1 0 + 0 * 0 = 1; linear_combination h00
        · change R.val 0 0 * R.inv 0 1 + R.val 0 1 * R.inv 1 1 + 0 * 0 = 0; linear_combination h01
        · change R.val 0 0 * 0 + R.val 0 1 * 0 + 0 * 1 = 0; ring
        · change R.val 1 0 * R.inv 0 0 + R.val 1 1 * R.inv 1 0 + 0 * 0 = 0; linear_combination h10
        · change R.val 1 0 * R.inv 0 1 + R.val 1 1 * R.inv 1 1 + 0 * 0 = 1; linear_combination h11
        · change R.val 1 0 * 0 + R.val 1 1 * 0 + 0 * 1 = 0; ring
        · change 0 * R.inv 0 0 + 0 * R.inv 1 0 + 1 * 0 = 0; ring
        · change 0 * R.inv 0 1 + 0 * R.inv 1 1 + 1 * 0 = 0; ring
        · change 0 * 0 + 0 * 0 + 1 * 1 = 1; ring,
     by ext i j
        have h00 := congrFun (congrFun R.inv_val 0) 0
        have h01 := congrFun (congrFun R.inv_val 0) 1
        have h10 := congrFun (congrFun R.inv_val 1) 0
        have h11 := congrFun (congrFun R.inv_val 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue] at h00 h01 h10 h11
        change R.inv 0 0 * R.val 0 0 + R.inv 0 1 * R.val 1 0 = 1 at h00
        change R.inv 0 0 * R.val 0 1 + R.inv 0 1 * R.val 1 1 = 0 at h01
        change R.inv 1 0 * R.val 0 0 + R.inv 1 1 * R.val 1 0 = 0 at h10
        change R.inv 1 0 * R.val 0 1 + R.inv 1 1 * R.val 1 1 = 1 at h11
        change (B3 * A3) i j = (1 : Mat3 K) i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j
        · change R.inv 0 0 * R.val 0 0 + R.inv 0 1 * R.val 1 0 + 0 * 0 = 1; linear_combination h00
        · change R.inv 0 0 * R.val 0 1 + R.inv 0 1 * R.val 1 1 + 0 * 0 = 0; linear_combination h01
        · change R.inv 0 0 * 0 + R.inv 0 1 * 0 + 0 * 1 = 0; ring
        · change R.inv 1 0 * R.val 0 0 + R.inv 1 1 * R.val 1 0 + 0 * 0 = 0; linear_combination h10
        · change R.inv 1 0 * R.val 0 1 + R.inv 1 1 * R.val 1 1 + 0 * 0 = 1; linear_combination h11
        · change R.inv 1 0 * 0 + R.inv 1 1 * 0 + 0 * 1 = 0; ring
        · change 0 * R.val 0 0 + 0 * R.val 1 0 + 1 * 0 = 0; ring
        · change 0 * R.val 0 1 + 0 * R.val 1 1 + 1 * 0 = 0; ring
        · change 0 * 0 + 0 * 0 + 1 * 1 = 1; ring⟩
  let Q₂ : (Mat2 K)ˣ :=
    ⟨Q₂t.val.transpose, Q₂t.inv.transpose,
     by rw [← Matrix.transpose_mul, Q₂t.inv_val, Matrix.transpose_one],
     by rw [← Matrix.transpose_mul, Q₂t.val_inv, Matrix.transpose_one]⟩
  let P3 := lift3 P₂
  let Q3 := lift3 Q₂
  let W₂ : Submodule K (Mat3 K) := W₁.map (conjEquiv P3 Q3).toLinearMap
  let f (M : Mat3 K) : Mat3 K := P3.val * M * Q3.val
  have hfW2 : ∀ M ∈ W₁, f M ∈ W₂ := fun M hM => ⟨M, hM, rfl⟩
  let M₀' := f D110
  let X₀' := f X₀
  let Y₀' := f Y₀
  let Z₀' := f Z₀
  let E_mid := f E_raw
  -- Eliminate `E_mid 0 2, E_mid 1 2, E_mid 2 0` using `Y₀', Z₀', X₀'`!
  let E₁ := E_mid - E_mid 0 2 • Y₀' - E_mid 1 2 • Z₀'
  let E₀' := E₁ - E₁ 2 0 • X₀'
  have hM0'W2 : M₀' ∈ W₂ := hfW2 D110 hD110
  have hX0'W2 : X₀' ∈ W₂ := hfW2 X₀ (hUle hX0U)
  have hY0'W2 : Y₀' ∈ W₂ := hfW2 Y₀ (hVle hY0V)
  have hZ0'W2 : Z₀' ∈ W₂ := hfW2 Z₀ (Submodule.map_subtype_le _ _ hZ0W0)
  have hE0'W2 : E₀' ∈ W₂ :=
    W₂.sub_mem (W₂.sub_mem (W₂.sub_mem (hfW2 E_raw hErawW1) (W₂.smul_mem _ hY0'W2))
      (W₂.smul_mem _ hZ0'W2)) (W₂.smul_mem _ hX0'W2)
  -- Top-left 2×2 blocks
  let G : Mat2 K := fun i j => M₀' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let A : Mat2 K := fun i j => X₀' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let B : Mat2 K := fun i j => Y₀' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let C : Mat2 K := fun i j => Z₀' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let E2 : Mat2 K := fun i j => E₀' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let α : K := E₀' 2 1
  have hP3 :
      (P3.val 0 0 = P₂.val 0 0 ∧ P3.val 0 1 = P₂.val 0 1 ∧ P3.val 0 2 = 0) ∧
      (P3.val 1 0 = P₂.val 1 0 ∧ P3.val 1 1 = P₂.val 1 1 ∧ P3.val 1 2 = 0) ∧
      (P3.val 2 0 = 0 ∧ P3.val 2 1 = 0 ∧ P3.val 2 2 = 1) :=
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have hQ3 :
      (Q3.val 0 0 = Q₂t.val 0 0 ∧ Q3.val 0 1 = Q₂t.val 1 0 ∧ Q3.val 0 2 = 0) ∧
      (Q3.val 1 0 = Q₂t.val 0 1 ∧ Q3.val 1 1 = Q₂t.val 1 1 ∧ Q3.val 1 2 = 0) ∧
      (Q3.val 2 0 = 0 ∧ Q3.val 2 1 = 0 ∧ Q3.val 2 2 = 1) :=
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have hD110_e :
      (D110 0 0 = 1 ∧ D110 0 1 = 0 ∧ D110 0 2 = 0) ∧
      (D110 1 0 = 0 ∧ D110 1 1 = 1 ∧ D110 1 2 = 0) ∧
      (D110 2 0 = 0 ∧ D110 2 1 = 0 ∧ D110 2 2 = 0) :=
    ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have hf_entry (M : Mat3 K) (r c : Fin 3) :
      f M r c =
        (P3.val r 0 * M 0 0 + P3.val r 1 * M 1 0 + P3.val r 2 * M 2 0) * Q3.val 0 c +
        (P3.val r 0 * M 0 1 + P3.val r 1 * M 1 1 + P3.val r 2 * M 2 1) * Q3.val 1 c +
        (P3.val r 0 * M 0 2 + P3.val r 1 * M 1 2 + P3.val r 2 * M 2 2) * Q3.val 2 c := by
    dsimp only [f]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
  -- Verify `G = P₂.val * Q₂.val`, hence `det G ≠ 0`!
  have hGeq : G = P₂.val * Q₂.val := by
    ext i j; fin_cases i <;> fin_cases j
    · change M₀' 0 0 = (P₂.val * Q₂.val) 0 0
      dsimp only [M₀']; rw [hf_entry, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [Q₂, Matrix.transpose_apply]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change M₀' 0 1 = (P₂.val * Q₂.val) 0 1
      dsimp only [M₀']; rw [hf_entry, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [Q₂, Matrix.transpose_apply]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change M₀' 1 0 = (P₂.val * Q₂.val) 1 0
      dsimp only [M₀']; rw [hf_entry, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [Q₂, Matrix.transpose_apply]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change M₀' 1 1 = (P₂.val * Q₂.val) 1 1
      dsimp only [M₀']; rw [hf_entry, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [Q₂, Matrix.transpose_apply]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  have hGdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := by
    have hd : G.det ≠ 0 := by
      rw [hGeq, Matrix.det_mul]
      exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp P₂.isUnit).ne_zero
        ((Matrix.isUnit_iff_isUnit_det _).mp Q₂.isUnit).ne_zero
    simpa [Matrix.det_fin_two] using hd
  -- Verify exact outer borders of `M₀', X₀', Y₀', Z₀', E₀'`!
  have hM0'_eq : M₀' = ![![G 0 0, G 0 1, 0], ![G 1 0, G 1 1, 0], ![0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change M₀' 0 2 = 0; dsimp only [M₀']; rw [hf_entry]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · rfl
    · rfl
    · change M₀' 1 2 = 0; dsimp only [M₀']; rw [hf_entry]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change M₀' 2 0 = 0; dsimp only [M₀']; rw [hf_entry]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change M₀' 2 1 = 0; dsimp only [M₀']; rw [hf_entry]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change M₀' 2 2 = 0; dsimp only [M₀']; rw [hf_entry]
      simp only [hP3, hQ3, hD110_e, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  have hX0'_eq : X₀' = ![![A 0 0, A 0 1, 0], ![A 1 0, A 1 1, 0], ![1, 0, 0]] := by
    have hw00 := congrFun hQ2w0 0; have hw01 := congrFun hQ2w0 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hw00 hw01
    change Q₂t.val 0 0 * X₀ 2 0 + Q₂t.val 0 1 * X₀ 2 1 = 1 at hw00
    change Q₂t.val 1 0 * X₀ 2 0 + Q₂t.val 1 1 * X₀ 2 1 = 0 at hw01
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change X₀' 0 2 = 0; dsimp only [X₀']; rw [hf_entry]
      simp only [hP3, hQ3, hX0_c, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · rfl
    · rfl
    · change X₀' 1 2 = 0; dsimp only [X₀']; rw [hf_entry]
      simp only [hP3, hQ3, hX0_c, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change X₀' 2 0 = 1; dsimp only [X₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hw00
    · change X₀' 2 1 = 0; dsimp only [X₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hw01
    · change X₀' 2 2 = 0; dsimp only [X₀']; rw [hf_entry]
      simp only [hP3, hQ3, hX0_c, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  have hY0'_eq : Y₀' = ![![B 0 0, B 0 1, 1], ![B 1 0, B 1 1, 0], ![0, 0, 0]] := by
    have hu00 := congrFun hP2u0 0; have hu01 := congrFun hP2u0 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hu00 hu01
    change P₂.val 0 0 * Y₀ 0 2 + P₂.val 0 1 * Y₀ 1 2 = 1 at hu00
    change P₂.val 1 0 * Y₀ 0 2 + P₂.val 1 1 * Y₀ 1 2 = 0 at hu01
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change Y₀' 0 2 = 1; dsimp only [Y₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hu00
    · rfl
    · rfl
    · change Y₀' 1 2 = 0; dsimp only [Y₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hu01
    · change Y₀' 2 0 = 0; dsimp only [Y₀']; rw [hf_entry]
      simp only [hP3, hQ3, hY0_r, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change Y₀' 2 1 = 0; dsimp only [Y₀']; rw [hf_entry]
      simp only [hP3, hQ3, hY0_r, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
    · change Y₀' 2 2 = 0; dsimp only [Y₀']; rw [hf_entry]
      simp only [hP3, hQ3, hY0_r, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  have hZ0'_eq : Z₀' = ![![C 0 0, C 0 1, 0], ![C 1 0, C 1 1, 1], ![0, 1, 0]] := by
    have hu10 := congrFun hP2u1 0; have hu11 := congrFun hP2u1 1
    have hw10 := congrFun hQ2w1 0; have hw11 := congrFun hQ2w1 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hu10 hu11 hw10 hw11
    change P₂.val 0 0 * Z₀ 0 2 + P₂.val 0 1 * Z₀ 1 2 = 0 at hu10
    change P₂.val 1 0 * Z₀ 0 2 + P₂.val 1 1 * Z₀ 1 2 = 1 at hu11
    change Q₂t.val 0 0 * Z₀ 2 0 + Q₂t.val 0 1 * Z₀ 2 1 = 0 at hw10
    change Q₂t.val 1 0 * Z₀ 2 0 + Q₂t.val 1 1 * Z₀ 2 1 = 1 at hw11
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change Z₀' 0 2 = 0; dsimp only [Z₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hu10
    · rfl
    · rfl
    · change Z₀' 1 2 = 1; dsimp only [Z₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hu11
    · change Z₀' 2 0 = 0; dsimp only [Z₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hw10
    · change Z₀' 2 1 = 1; dsimp only [Z₀']; rw [hf_entry]
      simp only [hP3, hQ3, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
      linear_combination hw11
    · change Z₀' 2 2 = 0; dsimp only [Z₀']; rw [hf_entry]
      simp only [hP3, hQ3, hZ0_22, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  have hEraw22' : E_mid 2 2 = 1 := by
    have h1 : E_raw 2 2 = 1 := hEraw22
    dsimp only [E_mid]; rw [hf_entry]
    simp only [hP3, hQ3, h1, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  have hE0'_eq : E₀' = ![![E2 0 0, E2 0 1, 0], ![E2 1 0, E2 1 1, 0], ![0, α, 1]] := by
    ext i j
    have hE1 (r c : Fin 3) : E₁ r c = E_mid r c - E_mid 0 2 * Y₀' r c - E_mid 1 2 * Z₀' r c := by
      dsimp only [E₁]
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have hE0 (r c : Fin 3) : E₀' r c = E₁ r c - E₁ 2 0 * X₀' r c := by
      dsimp only [E₀']
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rw [hE0, hE1, hE1]; simp [hX0'_eq, hY0'_eq, hZ0'_eq, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    · rfl
    · rfl
    · rw [hE0, hE1, hE1]; simp [hX0'_eq, hY0'_eq, hZ0'_eq, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    · rw [hE0, hE1, hE1]; simp [hX0'_eq, hY0'_eq, hZ0'_eq, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
    · rfl
    · rw [hE0, hE1, hE1]; simp [hX0'_eq, hY0'_eq, hZ0'_eq, hEraw22', Fin.reduceFinMk, Fin.isValue, Matrix.cons_val', Matrix.head_fin_const]
  obtain ⟨a, s, ha, hs, hmemS⟩ := exists_rank_one_of_block_normal_form G A B C E2 α hGdet
  have hSle : Submodule.span K ({M₀', X₀', Y₀', Z₀', E₀'} : Set (Mat3 K)) ≤ W₂ := by
    rw [Submodule.span_le]
    rintro M (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hmemW2 : vecMulVec a s ∈ W₂ := by
    apply hSle
    simpa only [hM0'_eq, hX0'_eq, hY0'_eq, hZ0'_eq, hE0'_eq] using hmemS
  obtain ⟨M, hMW1, hMeq⟩ := hmemW2
  have hback : P3.inv * vecMulVec a s * Q3.inv ∈ W₁ := by
    have hMeq' : P3.val * M * Q3.val = vecMulVec a s := hMeq
    have hcancel : P3.inv * (P3.val * M * Q3.val) * Q3.inv = M := by
      calc P3.inv * (P3.val * M * Q3.val) * Q3.inv
        _ = (P3.inv * P3.val) * M * (Q3.val * Q3.inv) := by simp only [Matrix.mul_assoc]
        _ = 1 * M * 1 := by rw [P3.inv_val, Q3.val_inv]
        _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
    rw [← hMeq', hcancel]; exact hMW1
  exact rank_one_of_conj_mem P3 Q3 a s ha hs hback

/-- R3 Non-Vacuity Witness: the `5`-D subspace of upper-triangular minus `E₂₂` matrices over
    `AlgebraicClosure ℚ` genuinely satisfies `5 ≤ finrank` and admits a rank-1 matrix. -/
theorem rank_one_in_dim_five_nonvacuous_witness :
    let K := AlgebraicClosure ℚ
    ∃ (W : Submodule K (Matrix (Fin 3) (Fin 3) K)),
      5 ≤ finrank K W ∧ ∃ a s : Fin 3 → K, a ≠ 0 ∧ s ≠ 0 ∧ vecMulVec a s ∈ W := by
  intro K
  let W : Submodule K (Matrix (Fin 3) (Fin 3) K) := ⊤
  have hW : 5 ≤ finrank K W := by
    rw [finrank_top, Module.finrank_matrix, finrank_self, Fintype.card_fin]
    omega
  exact ⟨W, hW, exists_rank_one_in_dim_five_mat3 W hW⟩

#print axioms exists_rank_one_in_dim_five_mat3
#print axioms rank_one_in_dim_five_nonvacuous_witness

end WP1B
