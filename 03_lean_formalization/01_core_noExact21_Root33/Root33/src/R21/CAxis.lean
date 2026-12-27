import R21.CBudget

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

def Outside (s : Fin 10) (k : Fin 5) : Prop := k ≠ (pairs s).1 ∧ k ≠ (pairs s).2

theorem face_outside : ∀ t : Fin 10,
    ((triples t).1 ≠ (pairs (faces t).1).1 ∧ (triples t).1 ≠ (pairs (faces t).1).2) ∧
    ((triples t).2.1 ≠ (pairs (faces t).2.1).1 ∧ (triples t).2.1 ≠ (pairs (faces t).2.1).2) ∧
    ((triples t).2.2 ≠ (pairs (faces t).2.2).1 ∧ (triples t).2.2 ≠ (pairs (faces t).2.2).2) :=
  by decide

set_option maxRecDepth 4000 in
theorem outside_face : ∀ s : Fin 10, ∀ k : Fin 5, k ≠ (pairs s).1 → k ≠ (pairs s).2 →
    ∃ t, ((faces t).1 = s ∧ (triples t).1 = k) ∨
      ((faces t).2.1 = s ∧ (triples t).2.1 = k) ∨
      ((faces t).2.2 = s ∧ (triples t).2.2 = k) := by decide

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def testAxis (K : Type u) [Field K] (s : Fin 10) (a b : Fin 3) : Three K :=
  fun c t d => if t = s then if c = a then if d = b then 1 else 0 else 0 else 0

theorem read_testAxis (W : Mat K) (s : Fin 10) (a b : Fin 3) (t : Fin 10) :
    readCopy W (testAxis K s a b) t = if t = s then W a b else 0 := by
  by_cases ht : t = s <;>
    simp [readCopy, dotProduct, Fintype.sum_prod_type, copyRight, testAxis, ht]

theorem flat_testAxis (X : Fin 5 → Mat K) (s : Fin 10) (a b : Fin 3)
    (hz : ∀ k, Outside s k → ∀ d, X k d b = 0) :
    triplicate (flat X) (testAxis K s a b) = 0 := by
  funext c t
  have hh (k : Fin 5) (r : Fin 10) (h : Outside r k) :
      X k *ᵥ testAxis K s a b c r = 0 := by
    funext d
    by_cases hr : r = s
    · subst r
      by_cases hc : c = a <;> simp [testAxis, Matrix.mulVec, dotProduct, hc,hz k h]
    · simp [testAxis, Matrix.mulVec, dotProduct, hr]
  obtain ⟨h1,h2,h3⟩ := face_outside t
  change X (triples t).1 *ᵥ testAxis K s a b c (faces t).1 -
    X (triples t).2.1 *ᵥ testAxis K s a b c (faces t).2.1 +
    X (triples t).2.2 *ᵥ testAxis K s a b c (faces t).2.2 = 0
  rw [hh _ _ h1,hh _ _ h2,hh _ _ h3,sub_zero,add_zero]

theorem SliceCover.outside_vanish (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (hc : J.card = 13) (hr : 26 ≤ (koszul X).rank)
    (s : Fin 10) (b : Fin 3) (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (i : Fin 21) (hi : i ∈ J) (a : Fin 3) (k : Fin 5) (hk : Outside s k) :
    trace (U i * X k) * W i a b = 0 := by
  have he := h.tight X hX hc hr _ (flat_testAxis X s a b hz) i hi
  obtain ⟨t,ht⟩ := outside_face s k hk.1 hk.2
  have e := congrFun he t
  obtain ⟨h1,h2,h3⟩ := faces_disjoint t
  simp only [wedgeTwo, LinearMap.coe_mk, AddHom.coe_mk, read_testAxis, weights, Pi.zero_apply] at e
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [Ne.symm h1,Ne.symm h2] using e
  · simpa [h1, Ne.symm h3] using e
  · simpa [h2,h3] using e

end R21
