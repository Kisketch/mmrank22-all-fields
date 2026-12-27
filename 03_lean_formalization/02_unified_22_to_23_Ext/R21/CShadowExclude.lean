import R21.CShadowRank

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K} {T : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

theorem SliceCover.single_read [IsAlgClosed K] (h : SliceCover U V W T J) (hc : J.card = 13)
    (Y : Fin 5 → Mat K) (hi : LinearIndependent K Y) (hm : ∀ i, Y i ∈ T)
    (v : Fin 3 → K) (k : Fin 5) (hn : Y k *ᵥ v ≠ 0)
    (hz : ∀ i, i ≠ k → Y i *ᵥ v = 0) : False := by
  let D := Submodule.span K (Set.range Y)
  let F := Submodule.span K (Set.range (Y ∘ k.succAbove))
  have hd : finrank K D = 5 := by unfold D; rw [finrank_span_eq_card hi,Fintype.card_fin]
  have hf : finrank K F = 4 := by
    have he := hi.comp k.succAbove (fun i j he => Fin.succAbove_right_injective he)
    unfold F
    rw [finrank_span_eq_card he,Fintype.card_fin]
  have hdt : D ≤ T := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  have hfd : F ≤ D := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  have h0 : ∀ A ∈ F, A *ᵥ v = 0 := by
    intro A ha
    induction ha using Submodule.span_induction with
    | mem z hmem =>
      obtain ⟨j,rfl⟩ := hmem
      exact hz _ (Fin.succAbove_ne k j)
    | zero => exact Matrix.zero_mulVec _
    | add A B _ _ hA hB => rw [Matrix.add_mulVec,hA,hB,add_zero]
    | smul c A _ hA => rw [Matrix.smul_mulVec,hA,smul_zero]
  have hD : SliceCover U V W D J := fun A ha => h A (hdt ha)
  have hh := hD.read_exclusion hd (four_lower D) F hfd hf v h0 (Y k)
    (Submodule.subset_span (Set.mem_range_self k)) hn
  omega

theorem shadow_independent (X : Fin 5 → Mat K) : LinearIndependent K (shadow X) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have e (r c : Fin 3) := congrArg (fun M : Mat K => M r c) ha
  have h1 : a 1 = 0 := by simpa [shadow,Matrix.sum_apply,Fin.sum_univ_succ] using e 0 2
  have h2 : a 2 = 0 := by simpa [shadow,Matrix.sum_apply,Fin.sum_univ_succ] using e 1 2
  have h3 : a 3 = 0 := by simpa [shadow,Matrix.sum_apply,Fin.sum_univ_succ] using e 2 0
  have h4 : a 4 = 0 := by simpa [shadow,Matrix.sum_apply,Fin.sum_univ_succ] using e 2 1
  have h0 : a 0 = 0 := by simpa [shadow,Matrix.sum_apply,Fin.sum_univ_succ,h1,h2,h3,h4] using e 0 0
  fin_cases i <;> assumption

theorem shadow_axes (X : Fin 5 → Mat K) : TwoAxes (shadow X) := by
  refine ⟨shadow_independent X,4,0,2,2,?_,?_,?_,?_⟩
  · intro k hk d
    fin_cases k <;> simp [Outside,pairs] at hk <;> fin_cases d <;> simp [shadow]
  · intro k hk d
    fin_cases k <;> simp [Outside,pairs,opposite] at hk <;> fin_cases d <;> simp [shadow]
  · let f : Fin 2 → Fin 3 → K := fun i => (shadow X (![1,2] i)).transpose 2
    have hli : LinearIndependent K f := by
      apply Fintype.linearIndependent_iff.mpr
      intro a ha i
      have he := congrFun ha i.castSucc
      fin_cases i <;> simpa [Finset.sum_apply,f,shadow] using he
    have hle : Submodule.span K (Set.range f) ≤ axisImage (shadow X) 2 := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨![1,2] i,rfl⟩
    have hr := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hr
    exact hr
  · let f : Fin 2 → Fin 3 → K := fun i => shadow X (![3,4] i) 2
    have hli : LinearIndependent K f := by
      apply Fintype.linearIndependent_iff.mpr
      intro a ha i
      have he := congrFun ha i.castSucc
      fin_cases i <;> simpa [Finset.sum_apply,f,shadow] using he
    have hle : Submodule.span K (Set.range f) ≤ axisImage (fun k => (shadow X k)ᵀ) 2 := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨![3,4] i,rfl⟩
    have hr := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli,Fintype.card_fin] at hr
    exact hr

theorem SliceCover.no_shadow [IsAlgClosed K] (h : SliceCover U V W T J) (hc : J.card = 13)
    (X : Fin 5 → Mat K) (hm : ∀ i, shadow X i ∈ T) : False := by
  have h24 := h.twoAxes_bound hc _ hm (shadow_axes X)
  rcases shadow_low h24 with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩
  · let v : Fin 3 → K := ![0,1,-X 4 1 1]
    have ht : LinearIndependent K (fun i => (shadow X i)ᵀ) := by
      let e := Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K
      exact (shadow_independent X).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    apply h.dual.single_read hc _ ht _ v 2
    · intro hz
      have := congrFun hz 2
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,shadow,v] using this
    · intro i hi
      funext d
      fin_cases i <;> simp at hi <;> fin_cases d <;>
        simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,shadow,v,h1,h2,h3,h4,h5]
    · intro i
      change ((shadow X i)ᵀ)ᵀ ∈ T
      rw [Matrix.transpose_transpose]
      exact hm i
  · let v : Fin 3 → K := ![0,1,-X 2 1 1]
    apply h.single_read hc _ (shadow_independent X) hm v 4
    · intro hz
      have := congrFun hz 2
      simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,shadow,v] using this
    · intro i hi
      funext d
      fin_cases i <;> simp at hi <;> fin_cases d <;>
        simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,shadow,v,h1,h2,h3,h4,h5]

end R21
