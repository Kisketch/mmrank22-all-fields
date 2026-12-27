import R21.CThickB

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

def revwPhysical (i : Fin 3) : ℕ := if i = 2 then 1 else 0
def revwAxis (k : Fin 5) : ℕ := if k = 0 then 0 else 1
def revwRow (t : Fin 10) : ℕ := if (triples t).1 = 0 then 2 else 1
def revwCol (s : Fin 10) : ℕ := if (pairs s).1 = 0 then 3 else 2
def revwR (i : Fin 30) : ℕ := revwRow (group i) + revwPhysical (slot i)
def revwC (i : Fin 30) : ℕ := revwCol (group i) - revwPhysical (slot i)

theorem revw_faces : ∀ t s : Fin 10,
    (pairs s = ((triples t).2.1,(triples t).2.2) → revwRow t + revwAxis (triples t).1 = revwCol s) ∧
    (pairs s = ((triples t).1,(triples t).2.2) → revwRow t + revwAxis (triples t).2.1 = revwCol s) ∧
    (pairs s = ((triples t).1,(triples t).2.1) → revwRow t + revwAxis (triples t).2.2 = revwCol s) := by
  decide

def OffsetA (X : Fin 5 → Mat K) : Prop :=
  ∀ k i j, i ≠ 2 ∨ j ≠ 2 → X k i j = axesA K k i j

theorem revw_eq (X : Fin 5 → Mat K) (hx : OffsetA X) (i j : Fin 30) (hle : revwR i ≤ revwC j) :
    koszul X i j = koszul (axesA K) i j := by
  unfold revwR revwC at hle
  have hm (k : Fin 5) (hk : revwRow (group i) + revwAxis k = revwCol (group j)) :
      X k (slot i) (slot j) = axesA K k (slot i) (slot j) := by
    apply hx
    by_contra! h
    have hm : revwAxis k ≤ 1 := by unfold revwAxis; split <;> decide
    rw [h.1,h.2] at hle
    have hh : revwPhysical 2 = 1 := rfl
    omega
  obtain ⟨h1,h2,h3⟩ := revw_faces (group i) (group j)
  simp only [koszul, Matrix.of_apply]
  split_ifs with h h' h''
  · exact hm _ (h1 h)
  · rw [hm _ (h2 h')]
  · exact hm _ (h3 h'')
  · rfl

theorem revaxis_zero (k : Fin 5) (a b : Fin 3)
    (h : revwPhysical a + revwPhysical b < revwAxis k) : axesA K k a b = 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [revwPhysical,revwAxis,axesA, Matrix.single_apply] at h ⊢

theorem revw_zero (i j : Fin 30) (hlt : revwR i < revwC j) :
    koszul (axesA K) i j = 0 := by
  unfold revwR revwC at hlt
  have hm (k : Fin 5) (hk : revwRow (group i) + revwAxis k = revwCol (group j)) :
      axesA K k (slot i) (slot j) = 0 := revaxis_zero k _ _ (by omega)
  obtain ⟨h1,h2,h3⟩ := revw_faces (group i) (group j)
  simp only [koszul, Matrix.of_apply]
  split_ifs with h h' h''
  · exact hm _ (h1 h)
  · rw [hm _ (h2 h'),neg_zero]
  · exact hm _ (h3 h'')
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem revw_sum : (∑ i : Fin 26, revwR (MinorA.r0 i)) = ∑ i : Fin 26, revwC (MinorA.c0 i) := by
  decide

theorem offset_rank (X : Fin 5 → Mat K) (hx : OffsetA X) : 26 ≤ (koszul X).rank := by
  let f := Int.castRingHom K
  have he : ((koszul X).submatrix MinorA.r0 MinorA.c0).det =
      ((koszul (axesA K)).submatrix MinorA.r0 MinorA.c0).det :=
    graded_det _ _ _ _ revw_sum (fun i j => revw_zero _ _) (fun i j => revw_eq X hx _ _)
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


variable {U V W : Terms K} {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem offset_independent (X : Fin 5 → Mat K) (hx : OffsetA X) :
    LinearIndependent K X := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he (r c : Fin 3) (hrc : r ≠ 2 ∨ c ≠ 2) :
      ∑ k, a k * axesA K k r c = 0 := by
    have hh := congrArg (fun B : Mat K => B r c) ha
    simpa [Matrix.sum_apply,fun k => hx k r c hrc] using hh
  fin_cases i
  · simpa [axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 0 1 (by decide)
  · simpa [axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 0 2 (by decide)
  · simpa [axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 1 2 (by decide)
  · simpa [axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 2 0 (by decide)
  · simpa [axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 2 1 (by decide)

theorem offset_image (X : Fin 5 → Mat K) (hx : OffsetA X) :
    2 ≤ finrank K (axisImage X 1) := by
  let p : Fin 2 → Fin 5 := ![0,4]
  let f : Fin 2 → Fin 3 → K := fun i => (X (p i)).transpose 1
  have hcol (k : Fin 5) (i : Fin 3) : X k i 1 = axesA K k i 1 :=
    hx k i 1 (Or.inr (by decide))
  have hli : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrFun ha ((![0,2] : Fin 2 → Fin 3) i)
    fin_cases i <;> simpa [Finset.sum_apply,f,p,hcol,axesA,Matrix.single_apply] using he
  have hle : Submodule.span K (Set.range f) ≤ axisImage X 1 := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  have hr := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hr
  exact hr

theorem SliceCover.offset_forbidden (h : SliceCover U V W T J) (hc : J.card = 13)
    (X : Fin 5 → Mat K) (hx : OffsetA X) (hm : ∀ k, X k ∈ T) : False := by
  have hz : ∀ k, Outside 3 k → ∀ d, X k d 1 = 0 := by
    intro k hk d
    rw [hx k d 1 (Or.inr (by decide))]
    fin_cases k <;> simp [Outside,pairs] at hk <;> simp [axesA,Matrix.single_apply]
  exact h.exclude_axis_general X hm hc (offset_rank X hx) 3 1 hz
    (offset_image X hx) (offSpace_three X (offset_independent X hx) 3)

end R21
