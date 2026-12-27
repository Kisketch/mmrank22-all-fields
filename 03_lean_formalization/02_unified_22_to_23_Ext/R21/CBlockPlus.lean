import R21.CStrip
import R21.CDual

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def CornerFour (T : Submodule K (Mat K)) : Prop :=
  finrank K T = 4 ∧ ∃ F H : Submodule K (Fin 3 → K),
    finrank K F = 2 ∧ finrank K H = 2 ∧
    (∀ A ∈ T, A.transpose ∈ matricesInto F) ∧ (∀ A ∈ T, A ∈ matricesInto H)

theorem CornerFour.dual {T : Submodule K (Mat K)} (h : CornerFour T) :
    CornerFour (transposeSpace T) := by
  obtain ⟨hd,F,H,hf,hh,hc,hr⟩ := h
  let e := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hi : Function.Injective e := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective
  have htop : T ≤ e.range := fun A _ => ⟨Aᵀ,Matrix.transpose_transpose A⟩
  refine ⟨(finrank_comap_of_injective_of_le_range e hi T htop).trans hd,H,F,hh,hf,?_,?_⟩
  · intro A ha
    exact hr Aᵀ ha
  · intro A ha
    simpa only [Matrix.transpose_transpose] using hc Aᵀ ha

theorem SliceCover.corner_read (h : SliceCover U V W D J)
    (T : Submodule K (Mat K)) (ht : T ≤ D) (hT : CornerFour T)
    (H : Submodule K (Fin 3 → K)) (hr : ∀ X ∈ T, X ∈ matricesInto H)
    (P : Mat K) (hp : P ∈ D) (hn : P ∉ matricesInto H) : 14 ≤ J.card := by
  classical
  have hinv : coordinateOrthogonal (coordinateOrthogonal H) = H := by
    apply LinearMap.BilinForm.orthogonal_orthogonal (coordinatePairing_nondegenerate (K := K))
    intro x y he
    change y ⬝ᵥ x = 0
    change x ⬝ᵥ y = 0 at he
    rwa [dotProduct_comm]
  have hsep : ∃ v ∈ coordinateOrthogonal H, P *ᵥ v ≠ 0 := by
    by_contra! hh
    apply hn
    rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le,← hinv]
    rintro _ ⟨i,rfl⟩ v hv
    change v ⬝ᵥ P i = 0
    rw [dotProduct_comm]
    exact congrFun (hh v hv) i
  obtain ⟨v,hv,hp'⟩ := hsep
  have hz (A : Mat K) (ha : A ∈ T) : A *ᵥ v = 0 := by
    funext j
    have he := hr A ha
    rw [mem_matricesInto,range_vecMulLinear,Submodule.span_le] at he
    exact hv (A j) (he (Set.mem_range_self j))
  obtain ⟨S,Z,_,hs,hc⟩ := h.strip_three T ht v hz P hp hp'
  obtain ⟨hd,F,G,hf,hg,h1,h2⟩ := hT
  have := hc.corner_four_lower hd F G hf hg h1 h2
  omega

theorem SliceCover.contains_corner (h : SliceCover U V W D J) (hd : 5 ≤ finrank K D)
    (T : Submodule K (Mat K)) (ht : T ≤ D) (hT : CornerFour T) : 14 ≤ J.card := by
  classical
  obtain ⟨F,H,hf,hh,hc,hr⟩ := hT.2
  by_cases hrow : ∀ P ∈ D, P ∈ matricesInto H
  · by_cases hcol : ∀ P ∈ D, P.transpose ∈ matricesInto F
    · obtain ⟨E,_,_,he,hE,_⟩ :=
        exists_rectangular_test_chart_rank D F H 2 2 hf hh hcol hrow
      have hle := (Submodule.finrank_mono hE).trans E.finrank_range_le
      have hu : finrank K D ≤ 4 := by simpa [Module.finrank_matrix] using hle
      omega
    · push Not at hcol
      obtain ⟨P,hp,hn⟩ := hcol
      apply h.dual.corner_read (transposeSpace T) (fun _ ha => ht ha) hT.dual F _ Pᵀ _ hn
      · intro A ha
        simpa only [Matrix.transpose_transpose] using hc Aᵀ ha
      · change (Pᵀ)ᵀ ∈ D
        rwa [Matrix.transpose_transpose]
  · push Not at hrow
    obtain ⟨P,hp,hn⟩ := hrow
    exact h.corner_read T ht hT H hr P hp hn

theorem Exact21.cornerCapacity (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (T : Submodule K (Mat K)) (ht : T ≤ sliceSpace E)
    (hT : CornerFour T) (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 := by
  have he := dim_sliceSpace E
  have hu := (h.cover_compl E I hi).contains_corner (by omega) T ht hT
  rw [Finset.card_compl,Fintype.card_fin] at hu
  omega

end R21
