import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
open Matrix Module
open scoped BigOperators

namespace Kernel21.C

abbrev Block (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Full (K : Type*) := Matrix (Fin 30) (Fin 30) K

def pairs : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def triples : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
def group (i : Fin 30) : Fin 10 := ⟨i.val / 3, Nat.div_lt_iff_lt_mul (by decide : 0 < 3) |>.mpr i.isLt⟩
def slot (i : Fin 30) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

def koszul {K : Type*} [CommRing K] (X : Fin 5 → Block K) : Full K :=
  Matrix.of fun i j =>
    let t := triples (group i)
    let s := pairs (group j)
    if s = (t.2.1,t.2.2) then X t.1 (slot i) (slot j)
    else if s = (t.1,t.2.2) then -X t.2.1 (slot i) (slot j)
    else if s = (t.1,t.2.1) then X t.2.2 (slot i) (slot j)
    else 0

def axesA (K : Type*) [CommRing K] : Fin 5 → Block K :=
  ![Matrix.single 0 1 1 - Matrix.single 1 0 1, Matrix.single 0 2 1,
    Matrix.single 1 2 1, Matrix.single 2 0 1, Matrix.single 2 1 1]

def axesB (K : Type*) [CommRing K] : Fin 5 → Block K :=
  ![Matrix.single 0 1 1 - Matrix.single 1 0 1, Matrix.single 0 2 1 - Matrix.single 2 0 1,
    Matrix.single 1 2 1, Matrix.single 2 1 1, Matrix.single 2 2 1]

theorem base_change {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (X : Fin 5 → Block K) :
    f.mapMatrix (koszul X) = koszul (fun i => f.mapMatrix (X i)) := by
  ext i j
  simp [koszul,apply_ite f]

theorem peel {n : ℕ} (A : Full ℤ) (r c : Fin (n+1) → Fin 30) (i j : Fin (n+1))
    (r' c' : Fin n → Fin 30)
    (hr : ∀ a, r (i.succAbove a) = r' a) (hc : ∀ a, c (j.succAbove a) = c' a)
    (hz : (∀ b, b ≠ j → A (r i) (c b) = 0) ∨ (∀ a, a ≠ i → A (r a) (c j) = 0)) :
    (A.submatrix r c).det =
      (-1 : ℤ)^(i.val+j.val) * A (r i) (c j) * (A.submatrix r' c').det := by
  have he : (A.submatrix r c).submatrix i.succAbove j.succAbove = A.submatrix r' c' := by
    rw [Matrix.submatrix_submatrix,show r ∘ i.succAbove = r' from funext hr,
      show c ∘ j.succAbove = c' from funext hc]
  rcases hz with h|h
  · rw [Matrix.det_succ_row _ i, Finset.sum_eq_single j]
    · rw [he];rfl
    · intro b _ hb
      rw [Matrix.submatrix_apply,h b hb,mul_zero,zero_mul]
    · simp
  · rw [Matrix.det_succ_column _ j, Finset.sum_eq_single i]
    · rw [he];rfl
    · intro a _ ha
      rw [Matrix.submatrix_apply,h a ha,mul_zero,zero_mul]
    · simp

def pick (n : ℕ) (s : List (Fin 30)) (i : Fin n) : Fin 30 := s.getD i.val 0

theorem rank26 {K : Type*} [Field K] (A : Full ℤ) (r c : Fin 26 → Fin 30)
    (h : (A.submatrix r c).det = 1 ∨ (A.submatrix r c).det = -1) :
    26 ≤ ((Int.castRingHom K).mapMatrix A).rank := by
  let f := Int.castRingHom K
  have he : (f.mapMatrix A).submatrix r c = f.mapMatrix (A.submatrix r c) := rfl
  have hu : IsUnit ((f.mapMatrix A).submatrix r c) := by
    rw [Matrix.isUnit_iff_isUnit_det,he,← RingHom.map_det]
    rcases h with h|h <;> simp [h]
  have hm := (f.mapMatrix A).rank_submatrix_le r c
  rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at hm
  exact hm

end Kernel21.C