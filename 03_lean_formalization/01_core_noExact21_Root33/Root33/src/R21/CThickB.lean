import R21.CGradeB

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem thickB_independent (X : Fin 5 → Mat K) (hx : ThickB X) :
    LinearIndependent K X := by
  have h0 (k : Fin 5) (i : Fin 3) : X k i 1 = axesB K k i 1 :=
    hx k i 1 (Or.inr (Or.inr (Or.inr (by decide))))
  have h1 (k : Fin 5) (i : Fin 3) : X k 2 i = axesB K k 2 i :=
    hx k 2 i (Or.inr (Or.inr (Or.inl (by decide))))
  have h2 (k : Fin 5) : X k 1 2 = axesB K k 1 2 :=
    hx k 1 2 (Or.inr (Or.inr (Or.inl (by decide))))
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he (r c : Fin 3) : ∑ k, a k * X k r c = 0 := by
    simpa [Matrix.sum_apply] using congrArg (fun B : Mat K => B r c) ha
  have e0 : a 0 = 0 := by simpa [h0,axesB,Matrix.single_apply,Fin.sum_univ_succ] using he 0 1
  have e1 : a 1 = 0 := by simpa [h1,axesB,Matrix.single_apply,Fin.sum_univ_succ] using he 2 0
  have e2 : a 2 = 0 := by simpa [h2,axesB,Matrix.single_apply,Fin.sum_univ_succ] using he 1 2
  have e3 : a 3 = 0 := by simpa [h1,axesB,Matrix.single_apply,Fin.sum_univ_succ] using he 2 1
  have e4 : a 4 = 0 := by simpa [h1,axesB,Matrix.single_apply,Fin.sum_univ_succ] using he 2 2
  fin_cases i <;> assumption

theorem thickB_image (X : Fin 5 → Mat K) (hx : ThickB X) :
    2 ≤ finrank K (axisImage X 1) := by
  let p : Fin 2 → Fin 5 := ![0,3]
  let f : Fin 2 → Fin 3 → K := fun i => (X (p i)).transpose 1
  have hcol (k : Fin 5) (i : Fin 3) : X k i 1 = axesB K k i 1 :=
    hx k i 1 (Or.inr (Or.inr (Or.inr (by decide))))
  have hli : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrFun ha ((![0,2] : Fin 2 → Fin 3) i)
    fin_cases i <;> simpa [Finset.sum_apply,f,p,hcol,axesB,Matrix.single_apply] using he
  have hle : Submodule.span K (Set.range f) ≤ axisImage X 1 := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  have hr := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hr
  exact hr

theorem SliceCover.thickB_forbidden (h : SliceCover U V W T J) (hc : J.card = 13)
    (X : Fin 5 → Mat K) (hx : ThickB X) (hm : ∀ k, X k ∈ T) : False := by
  have hz : ∀ k, Outside 2 k → ∀ d, X k d 1 = 0 := by
    intro k hk d
    rw [hx k d 1 (Or.inr (Or.inr (Or.inr (by decide))))]
    fin_cases k <;> simp [Outside,pairs] at hk <;> simp [axesB,Matrix.single_apply]
  exact h.exclude_axis_general X hm hc (thickB_rank X hx) 2 1 hz
    (thickB_image X hx) (offSpace_three X (thickB_independent X hx) 2)

theorem Exact21.thickB_capacity (h : Exact21 U V W) (E : Submodule K (Mat K))
    (P Q : (Mat K)ˣ) (X : Fin 5 → Mat K) (hx : ThickB X)
    (hm : ∀ k, (P : Mat K) * X k * (Q : Mat K) ∈ sliceSpace E)
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  by_contra! hb
  obtain ⟨S,hS,h8⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  have hc : Sᶜ.card = 13 := by simp [Finset.card_compl,h8]
  exact ((h.cover_compl E S (fun i hj => hi i (hS hj))).pull P Q).thickB_forbidden hc X hx hm

end R21
