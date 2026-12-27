import R21.CFactor

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

def cell (i : Fin 10) (j : Fin 3) : Fin 30 := ⟨3*i.val+j.val, by omega⟩

theorem cell_parts : ∀ i j, group (cell i j) = i ∧ slot (cell i j) = j := by decide

theorem cell_round : ∀ n : Fin 30, cell (group n) (slot n) = n := by decide

def cellEquiv : Fin 10 × Fin 3 ≃ Fin 30 where
  toFun x := cell x.1 x.2
  invFun n := (group n, slot n)
  left_inv := by rintro ⟨i,j⟩; exact Prod.ext (cell_parts i j).1 (cell_parts i j).2
  right_inv := cell_round

theorem face_test : ∀ t s : Fin 10,
    (pairs s = ((triples t).2.1,(triples t).2.2) ↔ s = (faces t).1) ∧
    (pairs s = ((triples t).1,(triples t).2.2) ↔ s = (faces t).2.1) ∧
    (pairs s = ((triples t).1,(triples t).2.1) ↔ s = (faces t).2.2) := by decide

theorem faces_disjoint : ∀ t : Fin 10, (faces t).1 ≠ (faces t).2.1 ∧
    (faces t).1 ≠ (faces t).2.2 ∧ (faces t).2.1 ≠ (faces t).2.2 := by decide

variable {K : Type u} [Field K]

def uncell : (Fin 30 → K) →ₗ[K] Fiber K where
  toFun x t a := x (cell t a)
  map_add' := by intro x y; rfl
  map_smul' := by intro a v; rfl

theorem uncell_injective : Function.Injective (uncell (K := K)) := by
  intro x y h
  funext n
  have e := congrFun (congrFun h (group n)) (slot n)
  change x (cell (group n) (slot n)) = y (cell (group n) (slot n)) at e
  rwa [cell_round] at e

theorem koszul_cell (X : Fin 5 → Mat K) (t s : Fin 10) (a b : Fin 3) :
    koszul X (cell t a) (cell s b) =
      (if s = (faces t).1 then X (triples t).1 a b else 0) -
      (if s = (faces t).2.1 then X (triples t).2.1 a b else 0) +
      (if s = (faces t).2.2 then X (triples t).2.2 a b else 0) := by
  obtain ⟨e1,e2,e3⟩ := face_test t s
  obtain ⟨d1,d2,d3⟩ := faces_disjoint t
  simp only [koszul, Matrix.of_apply, (cell_parts t a).1, (cell_parts t a).2,
    (cell_parts s b).1, (cell_parts s b).2, e1,e2,e3]
  split_ifs <;> simp_all

theorem uncell_koszul (X : Fin 5 → Mat K) (x : Fin 30 → K) :
    uncell (koszul X *ᵥ x) = flat X (uncell x) := by
  funext t a
  change (∑ n, koszul X (cell t a) n * x n) =
    (X (triples t).1 *ᵥ uncell x (faces t).1) a -
    (X (triples t).2.1 *ᵥ uncell x (faces t).2.1) a +
    (X (triples t).2.2 *ᵥ uncell x (faces t).2.2) a
  rw [← cellEquiv.sum_comp (fun n => koszul X (cell t a) n * x n), Fintype.sum_prod_type]
  simp only [cellEquiv, Equiv.coe_fn_mk, koszul_cell, add_mul, sub_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.ite_sum_zero]
  simp [Matrix.mulVec, dotProduct, uncell]

theorem koszul_rank_le_flat (X : Fin 5 → Mat K) :
    (koszul X).rank ≤ finrank K (flat X).range := by
  have hi : (koszul X).mulVecLin.range.map uncell ≤ (flat X).range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨uncell x,(uncell_koszul X x).symm⟩
  have hd := Submodule.finrank_mono hi
  rw [← (Submodule.equivMapOfInjective uncell uncell_injective _).finrank_eq,
    Matrix.finrank_range_mulVecLin] at hd
  exact hd

theorem Exact21.eight_koszul_bound {U V W : Terms K} (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (I : Finset (Fin 21)) (hc : I.card = 8)
    (hI : ∀ i ∈ I, U i ∈ E) (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ sliceSpace E) :
    (koszul X).rank ≤ 26 :=
  (koszul_rank_le_flat X).trans (h.eight_flat_bound E I hc hI X hX)

end R21
