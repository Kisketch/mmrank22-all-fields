import R21.CSplit
import R21.CModels

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.excludeA (h : SliceCover U V W D J) (hc : J.card = 13)
    (hx : ∀ k, axesA K k ∈ D) : False := by
  apply h.exclude_axis (axesA K) hx hc (modelA K) 3 1 _ ![0,2]
  · intro r
    fin_cases r
    · refine ⟨0,?_⟩
      intro d
      fin_cases d <;> simp [axesA, Matrix.single_apply]
    · refine ⟨4,?_⟩
      intro d
      fin_cases d <;> simp [axesA, Matrix.single_apply]
  · intro r
    fin_cases r
    · refine ⟨1,2,by unfold Outside; decide,?_⟩
      intro d
      fin_cases d <;> simp [axesA, Matrix.single_apply]
    · refine ⟨2,2,by unfold Outside; decide,?_⟩
      intro d
      fin_cases d <;> simp [axesA, Matrix.single_apply]
    · refine ⟨3,0,by unfold Outside; decide,?_⟩
      intro d
      fin_cases d <;> simp [axesA, Matrix.single_apply]
  · intro k hk d
    fin_cases k <;> simp [Outside, pairs] at hk <;> simp [axesA, Matrix.single_apply]

theorem Exact21.no_eight_A (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hx : ∀ k, axesA K k ∈ sliceSpace E)
    (I : Finset (Fin 21)) (hI : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  by_contra! hb
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  exact (h.cover_compl E S (fun i hi => hI i (hS hi))).excludeA
    (by simp [Finset.card_compl, hs]) hx

theorem SliceCover.excludeB (h : SliceCover U V W D J) (hc : J.card = 13)
    (hx : ∀ k, axesB K k ∈ D) : False := by
  apply h.exclude_axis (axesB K) hx hc (modelB K) 2 1 _ ![0,2]
  · intro r
    fin_cases r
    · refine ⟨0,?_⟩
      intro d
      fin_cases d <;> simp [axesB, Matrix.single_apply]
    · refine ⟨3,?_⟩
      intro d
      fin_cases d <;> simp [axesB, Matrix.single_apply]
  · intro r
    fin_cases r
    · refine ⟨1,2,by unfold Outside; decide,?_⟩
      intro d
      fin_cases d <;> simp [axesB, Matrix.single_apply]
    · refine ⟨2,2,by unfold Outside; decide,?_⟩
      intro d
      fin_cases d <;> simp [axesB, Matrix.single_apply]
    · refine ⟨4,2,by unfold Outside; decide,?_⟩
      intro d
      fin_cases d <;> simp [axesB, Matrix.single_apply]
  · intro k hk d
    fin_cases k <;> simp [Outside, pairs] at hk <;> simp [axesB, Matrix.single_apply]

theorem Exact21.no_eight_B (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hx : ∀ k, axesB K k ∈ sliceSpace E)
    (I : Finset (Fin 21)) (hI : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  by_contra! hb
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  exact (h.cover_compl E S (fun i hi => hI i (hS hi))).excludeB
    (by simp [Finset.card_compl, hs]) hx

end R21
