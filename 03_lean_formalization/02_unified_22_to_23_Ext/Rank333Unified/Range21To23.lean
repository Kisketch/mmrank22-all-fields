import MMRank.PublicTheorem
import Rank333.Laderman23

/-!
# Unified Exact Bilinear Rank Bounds: `21 ≤ R_K⟨3,3,3⟩ ≤ 23`

This bridge module merges:
1. **External Lower Bound (`R_K ≥ 21`)**: `MMRank.matrix_multiplication_length_ge_twenty_one`
   from vendored `proofs/mmrank21` (A. Ivanov, `AIV5/mmrank21`, commit
   `bcb9b1d3cfb03a7286d5494b4a1fdafe027d2777`, formalizing his descent method
   systematized in the author's prose report `survey/sources/mmrank21-lower-bound-21.pdf`).
2. **Project Pure-Lean Upper Bound (`R_K ≤ 23`)**: `Rank333.Laderman23.laderman_is_valid`
   from `proofs/lean/Rank333/Laderman23.lean` (machine-checked locally in pure Lean 4.36.0).

Keeping `proofs/lean/` (pure zero-Mathlib Lean 4.36.0) separate from this Mathlib umbrella
preserves lightweight local certification of all `Rank333.Round*Eliminations` modules while
providing a single unified Lean interface establishing `R_K⟨3,3,3⟩ ∈ {21, 22, 23}`.
-/

namespace Rank333Unified

open scoped BigOperators

section BridgeHelpers

private def toRank333CommRing (K : Type*) [Field K] : Rank333.CommRing K where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := _root_.add_assoc
  zero_add := _root_.zero_add
  add_neg_cancel := _root_.add_neg_cancel
  add_comm := _root_.add_comm
  mul_assoc := _root_.mul_assoc
  one_mul := _root_.one_mul
  mul_comm := _root_.mul_comm
  left_distrib := _root_.mul_add

private theorem sumFin_eq_finset_sum {K : Type*} [Field K] :
    ∀ {n : Nat} (f : Fin n → K),
      @Rank333.sumFin K (toRank333CommRing K) n f = ∑ i : Fin n, f i
  | 0, _ => by
      simp [Rank333.sumFin]
      rfl
  | n + 1, f => by
    change (@Rank333.sumFin K (toRank333CommRing K) n (fun i => f i.castSucc)) + f (Fin.last n) =
      ∑ i : Fin (n + 1), f i
    rw [sumFin_eq_finset_sum (n := n) (fun i => f i.castSucc), ← Fin.sum_univ_castSucc f]

private theorem sumFin2_eq_finset_sum {K : Type*} [Field K] (f : Fin 3 → Fin 3 → K) :
    @Rank333.sumFin K (toRank333CommRing K) 3
      (fun a => @Rank333.sumFin K (toRank333CommRing K) 3 (fun b => f a b)) =
    ∑ a : Fin 3, ∑ b : Fin 3, f a b := by
  rw [sumFin_eq_finset_sum]
  exact Finset.sum_congr rfl fun a _ => sumFin_eq_finset_sum _

private noncomputable def matTraceLinearForm (K : Type*) [Field K] (C : Rank333.Mat3 K) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] K where
  toFun A := ∑ a : Fin 3, ∑ b : Fin 3, C a b * A a b
  map_add' A B := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm]

end BridgeHelpers

/-- Unified range theorem over any field `K`:
1. Every exact bilinear `3 × 3` matrix multiplication algorithm of index type `I` has `21 ≤ |I|`
   (`MMRank.matrix_multiplication_length_ge_twenty_one`);
2. An explicit exact bilinear `3 × 3` algorithm of length `23` (`Fin 23`) exists over `K`,
   bridged directly from `Rank333.Laderman23` into `MMRank`'s linear-form signature. -/
theorem rank333_in_21_22_23 (K : Type*) [Field K] :
    (∀ {I : Type*} [Fintype I]
      (a b : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
      (W : I → Matrix (Fin 3) (Fin 3) K),
      (∀ A B : Matrix (Fin 3) (Fin 3) K, A * B = ∑ i, (a i A * b i B) • W i) →
      21 ≤ Fintype.card I) ∧
    (∃ (a b : Fin 23 → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
      (W : Fin 23 → Matrix (Fin 3) (Fin 3) K),
      (∀ A B : Matrix (Fin 3) (Fin 3) K, A * B = ∑ i, (a i A * b i B) • W i)) := by
  refine ⟨fun {I} _ a b W h => MMRank.matrix_multiplication_length_ge_twenty_one a b W h, ?_⟩
  letI : Rank333.CommRing K := toRank333CommRing K
  let S := Rank333.liftScheme K Rank333.ladermanU Rank333.ladermanV Rank333.ladermanW
  refine ⟨fun t => matTraceLinearForm K (S.U t),
          fun t => matTraceLinearForm K (S.V t),
          fun t => Matrix.of (S.W t), ?_⟩
  intro A B
  have hvalid : Rank333.evalScheme S A B = Rank333.matMul A B :=
    Rank333.laderman_is_valid K A B
  ext p q
  have hpq := congrArg (fun M => M p q) hvalid
  have hlhs :
      Rank333.evalScheme S A B p q =
        (∑ i : Fin 23,
          (matTraceLinearForm K (S.U i) A * matTraceLinearForm K (S.V i) B) •
            Matrix.of (S.W i)) p q := by
    simp only [Rank333.evalScheme, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, matTraceLinearForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sumFin_eq_finset_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change
      ((@Rank333.sumFin K (toRank333CommRing K) 3 fun a =>
          @Rank333.sumFin K (toRank333CommRing K) 3 fun b => S.U t a b * A a b) *
        (@Rank333.sumFin K (toRank333CommRing K) 3 fun c =>
          @Rank333.sumFin K (toRank333CommRing K) 3 fun d => S.V t c d * B c d)) * S.W t p q =
      ((∑ a : Fin 3, ∑ b : Fin 3, S.U t a b * A a b) *
        (∑ c : Fin 3, ∑ d : Fin 3, S.V t c d * B c d)) * S.W t p q
    rw [sumFin2_eq_finset_sum, sumFin2_eq_finset_sum]
  have hrhs : Rank333.matMul A B p q = (A * B) p q := by
    simp only [Rank333.matMul, Matrix.mul_apply, sumFin_eq_finset_sum]
    rfl
  exact (hrhs.symm.trans hpq.symm).trans hlhs

end Rank333Unified
