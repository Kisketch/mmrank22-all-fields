import R21.CPolarClose

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

theorem Exact21.no_eight_closed {K : Type u} [Field K] [IsAlgClosed K] {U V W : Terms K}
    (h : Exact21 U V W) (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) : False := by
  obtain ⟨h5,h13,hcov⟩ := h.eight_to_thirteen E hd I hi he
  obtain ⟨⟨⟨_,_,_,hr,_,hn,hn'⟩,hcon,_⟩,hdeep⟩ := h.deepEight E hd I hi he
  obtain ⟨hf,ht⟩ := polar_close h5 hr hn hn' hdeep hcon
  exact hcov.too_many h5 h13 hr hf ht

theorem Exact21.capFour_closed {K : Type u} [Field K] [IsAlgClosed K] {U V W : Terms K}
    (h : Exact21 U V W) : CapFour U := by
  apply h.capFour_iff.mpr
  rintro ⟨E,I,hd,hi,he,_⟩
  exact h.no_eight_closed E hd I hi he

theorem Exact21.capFour {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) : CapFour U :=
  h.cap_from_closure (fun _ _ _ he => he.capFour_closed)

theorem Exact21.four_space_seven {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 7 :=
  h.capFour E hd I hi

theorem Exact21.sixCapFour {K : Type u} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) :
    CapFour U ∧ CapFour V ∧ CapFour W ∧
    CapFour (fun i => (U i)ᵀ) ∧ CapFour (fun i => (V i)ᵀ) ∧ CapFour (fun i => (W i)ᵀ) :=
  ⟨h.capFour,h.cyclic.capFour,h.cyclic.cyclic.capFour,
    h.reflect.cyclic.capFour,h.reflect.capFour,h.reflect.cyclic.cyclic.capFour⟩

theorem capacity_three_slots (K : Type u) [Field K]
    (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B * A = ∑ i : Fin 21, (trace (U i * A) * trace (V i * B)) • W i)
    (E : Submodule K (Matrix (Fin 3) (Fin 3) K)) (hd : finrank K E = 4)
    (I : Finset (Fin 21)) :
    ((∀ i ∈ I, U i ∈ E) → I.card ≤ 7) ∧
    ((∀ i ∈ I, V i ∈ E) → I.card ≤ 7) ∧
    ((∀ i ∈ I, W i ∈ E) → I.card ≤ 7) := by
  have he : Exact21 U V W := h
  exact ⟨he.capFour E hd I,he.cyclic.capFour E hd I,he.cyclic.cyclic.capFour E hd I⟩

end R21
