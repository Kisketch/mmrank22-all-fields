import R21.CGeneral
import R21.CCut

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

def otherThree : Fin 10 → Fin 3 → Fin 5 :=
  ![![2,3,4],![1,3,4],![1,2,4],![1,2,3],![0,3,4],
    ![0,2,4],![0,2,3],![0,1,4],![0,1,3],![0,1,2]]

theorem otherThree_inj : ∀ s : Fin 10, ∀ i j : Fin 3, otherThree s i = otherThree s j → i = j :=
  by decide

theorem otherThree_out : ∀ s : Fin 10, ∀ i : Fin 3, Outside s (otherThree s i) := by
  unfold Outside
  decide

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem offSpace_three (X : Fin 5 → Mat K) (hx : LinearIndependent K X) (s : Fin 10) :
    3 ≤ finrank K (offSpace X s) := by
  have hinj : Function.Injective (otherThree s) := fun i j => otherThree_inj s i j
  have he := finrank_span_eq_card (hx.comp _ hinj)
  have hs : Submodule.span K (Set.range (X ∘ otherThree s)) ≤ offSpace X s := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨otherThree s i,otherThree_out s i,rfl⟩
  have h := Submodule.finrank_mono hs
  rw [he,Fintype.card_fin] at h
  exact h

theorem SliceCover.rank_le_25 (h : SliceCover U V W D J)
    (hc : J.card = 13) (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (hx : LinearIndependent K X) (s : Fin 10) (b : Fin 3)
    (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (hp : 2 ≤ finrank K (axisImage X b)) : (koszul X).rank ≤ 25 := by
  by_contra! hr
  exact h.exclude_axis_general X hX hc hr s b hz hp (offSpace_three X hx s)

theorem Exact21.four_le_ten (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (he : finrank K E = 4)
    (I : Finset (Fin 21)) (hI : ∀ i ∈ I, U i ∈ E) : I.card ≤ 10 := by
  have hd := dim_sliceSpace E
  have hh := (h.cover_compl E I hI).dim_plus_six (by omega)
  rw [Finset.card_compl, Fintype.card_fin] at hh
  omega

theorem Exact21.eight_residual (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (he : finrank K E = 4)
    (I : Finset (Fin 21)) (hi : I.card = 8) (hI : ∀ i ∈ I, U i ∈ E) :
    ¬ModelOrbit E ∧ finrank K (sliceSpace E) = 5 ∧ Iᶜ.card = 13 ∧
    SliceCover U V W (sliceSpace E) Iᶜ ∧
    ∀ X : Fin 5 → Mat K, (∀ k, X k ∈ sliceSpace E) →
      (koszul X).rank ≤ 26 ∧
      (25 ≤ (koszul X).rank → ∀ i ∈ Iᶜ, ∃ k, trace (U i * X k) ≠ 0) ∧
      (LinearIndependent K X → ∀ s b, (∀ k, Outside s k → ∀ d, X k d b = 0) →
        2 ≤ finrank K (axisImage X b) → (koszul X).rank ≤ 25) := by
  obtain ⟨hd,hc,hcov⟩ := h.eight_to_thirteen E he I hi hI
  refine ⟨?_,hd,hc,hcov,?_⟩
  · intro hm
    have := h.orbitCapacity E hm I hI
    omega
  · intro X hX
    exact ⟨h.eight_koszul_bound E I hi hI X hX,
      hcov.active X hX hc, hcov.rank_le_25 hc X hX⟩

end R21
