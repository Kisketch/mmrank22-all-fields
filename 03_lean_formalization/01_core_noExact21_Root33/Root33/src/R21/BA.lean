import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
open Matrix
open scoped BigOperators
universe u
namespace R21

abbrev Mat (K : Type u) := Matrix (Fin 3) (Fin 3) K
abbrev Terms (K : Type u) := Fin 21 → Mat K

variable {K : Type u} [Field K]

def Exact21 (U V W : Terms K) : Prop :=
  ∀ A B : Mat K, B * A =
    ∑ i : Fin 21, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i

def Trilinear21 (U V W : Terms K) : Prop :=
  ∀ A B C : Mat K, Matrix.trace (C * (B * A)) =
    ∑ i : Fin 21, Matrix.trace (U i * A) * Matrix.trace (V i * B) * Matrix.trace (W i * C)

theorem trace_expansion (U V W : Terms K) (A B C : Mat K) :
    Matrix.trace (C * (∑ i : Fin 21, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i)) =
      ∑ i : Fin 21, Matrix.trace (U i * A) * Matrix.trace (V i * B) * Matrix.trace (W i * C) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_mul_comm C]

theorem exact_iff_trilinear (U V W : Terms K) : Exact21 U V W ↔ Trilinear21 U V W := by
  constructor
  · intro h A B C
    rw [h A B]
    exact trace_expansion U V W A B C
  · intro h A B
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro C
    exact (h A B C).trans (trace_expansion U V W A B C).symm

theorem Exact21.cyclic {U V W : Terms K} (h : Exact21 U V W) : Exact21 V W U := by
  apply (exact_iff_trilinear V W U).mpr
  intro B C A
  have ht := (exact_iff_trilinear U V W).mp h A B C
  rw [Matrix.trace_mul_comm A, Matrix.mul_assoc]
  rw [ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm _ (Matrix.trace (U i * A)),mul_assoc]

theorem Exact21.reflect {U V W : Terms K} (h : Exact21 U V W) :
    Exact21 (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) := by
  intro A B
  have h0 := congrArg Matrix.transpose (h Bᵀ Aᵀ)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose] at h0
  rw [h0,Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  have flip (X Y : Mat K) : Matrix.trace (Xᵀ * Y) = Matrix.trace (X * Yᵀ) := by
    simpa only [Matrix.transpose_transpose] using (Matrix.trace_transpose_mul X Yᵀ)
  rw [Matrix.transpose_smul]
  change _ = (Matrix.trace ((V i)ᵀ * A) * Matrix.trace ((U i)ᵀ * B)) • (W i)ᵀ
  rw [flip,flip,mul_comm]

theorem root_reduction :
    (¬ ∃ U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K,
      ∀ A B : Matrix (Fin 3) (Fin 3) K,
        B * A = ∑ i : Fin 21, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i) ↔
    (∀ U V W : Terms K, ¬ Trilinear21 U V W) := by
  constructor
  · intro h U V W ht
    exact h ⟨U,V,W,(exact_iff_trilinear U V W).mpr ht⟩
  · rintro h ⟨U,V,W,he⟩
    exact h U V W ((exact_iff_trilinear U V W).mp he)

#print axioms exact_iff_trilinear
#print axioms Exact21.cyclic
#print axioms Exact21.reflect
#print axioms root_reduction
end R21
