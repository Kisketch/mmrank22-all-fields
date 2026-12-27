import R21.CSupport
import R21.CGate

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {D : Submodule K (Mat K)}

theorem trans_twice (E : Submodule K (Mat K)) : transposeSpace (transposeSpace E) = E := by
  ext A
  change (Aᵀ)ᵀ ∈ E ↔ A ∈ E
  rw [Matrix.transpose_transpose]

theorem trans_dim (E : Submodule K (Mat K)) : finrank K (transposeSpace E) = finrank K E := by
  let e := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hi : Function.Injective e := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective
  have ht : E ≤ e.range := fun A _ => ⟨Aᵀ,Matrix.transpose_transpose A⟩
  exact MMRank.finrank_comap_of_injective_of_le_range e hi E ht

theorem trans_slice (E : Submodule K (Mat K)) :
    sliceSpace (transposeSpace E) = transposeSpace (sliceSpace E) := by
  ext A
  change A ∈ sliceSpace (transposeSpace E) ↔ Aᵀ ∈ sliceSpace E
  rw [mem_sliceSpace, mem_sliceSpace]
  constructor
  · intro h C hc
    rw [← Matrix.trace_transpose_mul]
    exact h Cᵀ (show (Cᵀ)ᵀ ∈ E by rwa [Matrix.transpose_transpose])
  · intro h C hc
    have he := h Cᵀ hc
    rw [Matrix.trace_transpose_mul] at he
    exact he

theorem FourLower.dual (h : FourLower D) : FourLower (transposeSpace D) := by
  intro T ht hd hn U V W S hcov
  have hsub : transposeSpace T ≤ D := by
    intro A ha
    have hm : (Aᵀ)ᵀ ∈ D := ht ha
    rwa [Matrix.transpose_transpose] at hm
  have hne : ¬ CornerFour (transposeSpace T) := fun hh => hn (by
    simpa only [trans_twice] using hh.dual)
  exact h _ hsub ((trans_dim T).trans hd) hne _ _ _ _ hcov.dual

theorem Exact21.both_reads (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hd : finrank K E = 4) (h4 : FourLower (sliceSpace E))
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E)
    (v : Fin 3 → K) (hv : v ≠ 0) :
    2 ≤ finrank K (evalOn (sliceSpace E) v).range ∧
    2 ≤ finrank K (evalOn (transposeSpace (sliceSpace E)) v).range := by
  refine ⟨h.read_dimension E hd h4 I hi he v hv,?_⟩
  have hh : FourLower (sliceSpace (transposeSpace E)) := by rw [trans_slice]; exact h4.dual
  have ht := h.reflect.cyclic.read_dimension (transposeSpace E) ((trans_dim E).trans hd)
    hh I hi (by
      intro i hI
      change ((U i)ᵀ)ᵀ ∈ E
      rw [Matrix.transpose_transpose]
      exact he i hI) v hv
  rwa [trans_slice] at ht

def NoCorner (D : Submodule K (Mat K)) : Prop :=
  ∀ T : Submodule K (Mat K), T ≤ D → ¬ CornerFour T

theorem Exact21.open_eight (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) :
    RemainingEight U V W E I ∧ NoCorner (sliceSpace E) ∧
    (FourLower (sliceSpace E) → ∀ v : Fin 3 → K, v ≠ 0 →
       2 ≤ finrank K (evalOn (sliceSpace E) v).range ∧
       2 ≤ finrank K (evalOn (transposeSpace (sliceSpace E)) v).range) := by
  refine ⟨h.remainingEight E hd I hi he,?_,fun h4 => h.both_reads E hd h4 I hi he⟩
  intro T ht hT
  have := h.cornerCapacity E hd T ht hT I he
  omega

end R21
