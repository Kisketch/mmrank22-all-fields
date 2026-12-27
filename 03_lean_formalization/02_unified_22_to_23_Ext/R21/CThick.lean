import R21.CGrade

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem thick_independent (X : Fin 5 → Mat K) (hx : ThickA X) :
    LinearIndependent K X := by
  have h0 (k : Fin 5) (i : Fin 3) : X k i 2 = axesA K k i 2 := hx k i 2 (Or.inr (Or.inr rfl))
  have h1 (k : Fin 5) (i : Fin 3) : X k 2 i = axesA K k 2 i := hx k 2 i (Or.inr (Or.inl rfl))
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he (r c : Fin 3) : ∑ k, a k * X k r c = 0 := by
    simpa [Matrix.sum_apply] using congrArg (fun B : Mat K => B r c) ha
  have e1 : a 1 = 0 := by simpa [h0,axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 0 2
  have e2 : a 2 = 0 := by simpa [h0,axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 1 2
  have e3 : a 3 = 0 := by simpa [h1,axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 2 0
  have e4 : a 4 = 0 := by simpa [h1,axesA,Matrix.single_apply,Fin.sum_univ_succ] using he 2 1
  have e0 : a 0 = 0 := by
    simpa [Fin.sum_univ_succ,e1,e2,e3,e4,hx 0 0 1 (Or.inl rfl),axesA,Matrix.single_apply]
      using he 0 1
  fin_cases i <;> assumption

theorem thick_image (X : Fin 5 → Mat K) (hx : ThickA X) :
    2 ≤ finrank K (axisImage X 2) := by
  let p : Fin 2 → Fin 5 := ![1,2]
  let f : Fin 2 → Fin 3 → K := fun i => (X (p i)).transpose 2
  have hcol (k : Fin 5) (i : Fin 3) : X k i 2 = axesA K k i 2 := hx k i 2 (Or.inr (Or.inr rfl))
  have hli : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := congrFun ha i.castSucc
    fin_cases i <;> simpa [Finset.sum_apply,f,p,hcol,axesA,Matrix.single_apply] using he
  have hle : Submodule.span K (Set.range f) ≤ axisImage X 2 := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p i,rfl⟩
  have hr := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hr
  exact hr

theorem SliceCover.thick_forbidden (h : SliceCover U V W T J) (hc : J.card = 13)
    (X : Fin 5 → Mat K) (hx : ThickA X) (hm : ∀ k, X k ∈ T) : False := by
  have hz : ∀ k, Outside 4 k → ∀ d, X k d 2 = 0 := by
    intro k hk d
    rw [hx k d 2 (Or.inr (Or.inr rfl))]
    fin_cases k <;> simp [Outside,pairs] at hk <;> simp [axesA,Matrix.single_apply]
  exact h.exclude_axis_general X hm hc (thick_rank X hx) 4 2 hz
    (thick_image X hx) (offSpace_three X (thick_independent X hx) 4)

theorem Exact21.thick_capacity (h : Exact21 U V W) (E : Submodule K (Mat K))
    (P Q : (Mat K)ˣ) (X : Fin 5 → Mat K) (hx : ThickA X)
    (hm : ∀ k, (P : Mat K) * X k * (Q : Mat K) ∈ sliceSpace E)
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  by_contra! hb
  obtain ⟨S,hS,h8⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  have hc : Sᶜ.card = 13 := by simp [Finset.card_compl,h8]
  exact ((h.cover_compl E S (fun i hj => hi i (hS hj))).pull P Q).thick_forbidden hc X hx hm

end R21
