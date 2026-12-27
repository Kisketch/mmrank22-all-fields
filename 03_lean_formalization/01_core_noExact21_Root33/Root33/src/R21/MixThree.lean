import R21.Shapes

set_option autoImplicit false
open scoped Classical

namespace R21.Outside

theorem mixed_three_det {K I : Type*} [Field K]
    (a b : I → K) (hb : ∀ i, b i ≠ 0)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (p q k : I) (hpoints : ∀ i, i = p ∨ i = q ∨ i = k) :
    a p * b q - a q * b p ≠ 0 := by
  intro hz
  have he : a p / b p = a q / b q :=
    (div_eq_div_iff (hb p) (hb q)).mpr (sub_eq_zero.mp hz)
  obtain ⟨i, hi₁, hi₂⟩ := hcover (a p / b p) (a k / b k)
  rcases hpoints i with rfl | rfl | rfl
  · exact hi₁ rfl
  · exact hi₁ he.symm
  · exact hi₂ rfl

private theorem mixed_three_coefficients_at {K I : Type*} [Field K] [DecidableEq I]
    (a b u : I → K) (hb : ∀ i, b i ≠ 0)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (p q k : I) (hp : p ≠ k) (hq : q ≠ k)
    (hpoints : ∀ i, i = p ∨ i = q ∨ i = k) :
    ∃ c d t : K, ∀ i, u i = c * a i + d * b i + if i = k then t else 0 := by
  classical
  let D := a p * b q - a q * b p
  have hD : D ≠ 0 := mixed_three_det a b hb hcover p q k hpoints
  let c := (u p * b q - u q * b p) / D
  let d := (a p * u q - a q * u p) / D
  have hsolve :
      ∀ i, i = p ∨ i = q → u i = c * a i + d * b i := by
    intro i hi
    rcases hi with rfl | rfl <;>
      dsimp only [c, d] <;> field_simp [hD] <;> dsimp only [D] <;> ring
  refine ⟨c, d, u k - (c * a k + d * b k), fun i => ?_⟩
  rcases hpoints i with rfl | rfl | rfl
  · simpa only [ite_eq_right hp, add_zero] using hsolve i (Or.inl rfl)
  · simpa only [ite_eq_right hq, add_zero] using hsolve i (Or.inr rfl)
  · rw [ite_eq_left rfl]; ring

theorem mixed_three_coefficients_fin {K : Type*} [Field K]
    (a b u : Fin 3 → K) (hb : ∀ i, b i ≠ 0)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (k : Fin 3) :
    ∃ c d t : K, ∀ i, u i = c * a i + d * b i + if i = k then t else 0 := by
  fin_cases k
  · exact mixed_three_coefficients_at a b u hb hcover 1 2 0 (by decide) (by decide) (by decide)
  · exact mixed_three_coefficients_at a b u hb hcover 0 2 1 (by decide) (by decide) (by decide)
  · exact mixed_three_coefficients_at a b u hb hcover 0 1 2 (by decide) (by decide) (by decide)

theorem mixed_three_coefficients {K I : Type*} [Field K] [Fintype I]
    (hI : Fintype.card I = 3) (a b u : I → K) (hb : ∀ i, b i ≠ 0)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (k : I) :
    ∃ c d t : K, ∀ i, u i = c * a i + d * b i + if i = k then t else 0 := by
  classical
  let e : I ≃ Fin 3 := Fintype.equivFinOfCardEq hI
  have hcover' (r s : K) : ∃ i, a (e.symm i) / b (e.symm i) ≠ r ∧
      a (e.symm i) / b (e.symm i) ≠ s := by
    obtain ⟨i, hi⟩ := hcover r s
    exact ⟨e i, by simpa only [e.symm_apply_apply] using hi⟩
  obtain ⟨c, d, t, h⟩ := mixed_three_coefficients_fin (a ∘ e.symm) (b ∘ e.symm)
    (u ∘ e.symm) (fun i => hb (e.symm i)) hcover' (e k)
  refine ⟨c, d, t, fun i => ?_⟩
  simpa only [Function.comp_apply, e.symm_apply_apply, e.injective.eq_iff] using h (e i)

theorem mixed_three_span {K I H : Type*} [Field K] [Fintype I]
    [AddCommGroup H] [Module K H]
    (hI : Fintype.card I = 3) (a b : I → K) (X : I → H) (hb : ∀ i, b i ≠ 0)
    (hcover : ∀ r s : K, ∃ i, a i / b i ≠ r ∧ a i / b i ≠ s)
    (k i : I) :
    X i ∈ Submodule.span K
      {∑ j, a j • X j, ∑ j, b j • X j, X k} := by
  classical
  let u : I → K := fun j => if j = i then 1 else 0
  obtain ⟨c, d, t, h⟩ := mixed_three_coefficients hI a b u hb hcover k
  have he : X i = c • (∑ j, a j • X j) + d • (∑ j, b j • X j) + t • X k := by
    calc
      X i = ∑ j, u j • X j := by simp [u, ite_smul]
      _ = ∑ j, (c * a j + d * b j + if j = k then t else 0) • X j := by
        exact Finset.sum_congr rfl fun j _ => congrArg (fun r : K => r • X j) (h j)
      _ = _ := by
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
        simp [ite_smul]
  let P := Submodule.span K {∑ j, a j • X j, ∑ j, b j • X j, X k}
  change X i ∈ P
  rw [he]
  exact P.add_mem
    (P.add_mem (P.smul_mem _ (Submodule.subset_span (by simp)))
      (P.smul_mem _ (Submodule.subset_span (by simp))))
    (P.smul_mem _ (Submodule.subset_span (by simp)))

#print axioms mixed_three_coefficients
#print axioms mixed_three_span
end R21.Outside
