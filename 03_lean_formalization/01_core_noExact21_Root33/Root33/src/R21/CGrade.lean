import R21.CFourDone

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

theorem graded_det {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n K)
    (r c : n → ℕ) (hs : ∑ i, r i = ∑ i, c i)
    (hz : ∀ i j, r i < c j → A i j = 0)
    (he : ∀ i j, r i ≤ c j → B i j = A i j) : B.det = A.det := by
  rw [Matrix.det_apply,Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hn : ∃ i, r (σ i) < c i
  · obtain ⟨i,hi⟩ := hn
    have ha := hz (σ i) i hi
    have hb := (he (σ i) i hi.le).trans ha
    have e1 : (∏ x, B (σ x) x) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hb
    have e2 : (∏ x, A (σ x) x) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) ha
    rw [e1,e2]
  push Not at hn
  have hsum := (Equiv.sum_comp σ r).trans hs
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply he
  by_contra! hlt
  have hu := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hn j) ⟨i,hi,hlt⟩
  exact hu.ne hsum.symm

def wPhysical (i : Fin 3) : ℕ := if i = 2 then 0 else 1
def wAxis (k : Fin 5) : ℕ := if k = 0 then 2 else 1
def wRow (t : Fin 10) : ℕ := if (triples t).1 = 0 then 2 else 3
def wCol (s : Fin 10) : ℕ := if (pairs s).1 = 0 then 3 else 4
def wR (i : Fin 30) : ℕ := wRow (group i) + wPhysical (slot i)
def wC (i : Fin 30) : ℕ := wCol (group i) - wPhysical (slot i)

theorem w_faces : ∀ t s : Fin 10,
    (pairs s = ((triples t).2.1,(triples t).2.2) → wRow t + wAxis (triples t).1 = wCol s) ∧
    (pairs s = ((triples t).1,(triples t).2.2) → wRow t + wAxis (triples t).2.1 = wCol s) ∧
    (pairs s = ((triples t).1,(triples t).2.1) → wRow t + wAxis (triples t).2.2 = wCol s) := by
  decide

def ThickA (X : Fin 5 → Mat K) : Prop :=
  ∀ k i j, k = 0 ∨ i = 2 ∨ j = 2 → X k i j = axesA K k i j

theorem w_eq (X : Fin 5 → Mat K) (hx : ThickA X) (i j : Fin 30) (hle : wR i ≤ wC j) :
    koszul X i j = koszul (axesA K) i j := by
  unfold wR wC at hle
  have hm (k : Fin 5) (hk : wRow (group i) + wAxis k = wCol (group j)) :
      X k (slot i) (slot j) = axesA K k (slot i) (slot j) := by
    apply hx
    by_contra! h
    simp [wAxis,h.1] at hk
    simp [wPhysical,h.2.1,h.2.2] at hle
    omega
  obtain ⟨h1,h2,h3⟩ := w_faces (group i) (group j)
  simp only [koszul, Matrix.of_apply]
  split_ifs with h h' h''
  · exact hm _ (h1 h)
  · rw [hm _ (h2 h')]
  · exact hm _ (h3 h'')
  · rfl

theorem axis_zero (k : Fin 5) (a b : Fin 3)
    (h : wPhysical a + wPhysical b < wAxis k) : axesA K k a b = 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [wPhysical,wAxis,axesA, Matrix.single_apply] at h ⊢

theorem w_zero (i j : Fin 30) (hlt : wR i < wC j) :
    koszul (axesA K) i j = 0 := by
  unfold wR wC at hlt
  have hm (k : Fin 5) (hk : wRow (group i) + wAxis k = wCol (group j)) :
      axesA K k (slot i) (slot j) = 0 := axis_zero k _ _ (by omega)
  obtain ⟨h1,h2,h3⟩ := w_faces (group i) (group j)
  simp only [koszul, Matrix.of_apply]
  split_ifs with h h' h''
  · exact hm _ (h1 h)
  · rw [hm _ (h2 h'),neg_zero]
  · exact hm _ (h3 h'')
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem w_sum : (∑ i : Fin 26, wR (MinorA.r0 i)) = ∑ i : Fin 26, wC (MinorA.c0 i) := by
  decide

theorem thick_rank (X : Fin 5 → Mat K) (hx : ThickA X) : 26 ≤ (koszul X).rank := by
  let f := Int.castRingHom K
  have he : ((koszul X).submatrix MinorA.r0 MinorA.c0).det =
      ((koszul (axesA K)).submatrix MinorA.r0 MinorA.c0).det :=
    graded_det _ _ _ _ w_sum (fun i j => w_zero _ _) (fun i j => w_eq X hx _ _)
  have hc : (koszul (axesA K)).submatrix MinorA.r0 MinorA.c0 =
      f.mapMatrix (MinorA.A.submatrix MinorA.r0 MinorA.c0) := by
    rw [← a_cast]
    rfl
  have hu : IsUnit ((koszul X).submatrix MinorA.r0 MinorA.c0) := by
    rw [Matrix.isUnit_iff_isUnit_det,he,hc,← RingHom.map_det,MinorA.signed]
    simp [f]
  have hm := (koszul X).rank_submatrix_le MinorA.r0 MinorA.c0
  rw [Matrix.rank_of_isUnit _ hu,Fintype.card_fin] at hm
  exact hm

end R21
