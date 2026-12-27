import R21.CFront
import R21.CDescent

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}

def ExclusionTest (E : Submodule K (Mat K)) : Prop :=
  ModelOrbit E ∨ AxisCertificate E ∨ CommCertificate E

def TestedSeven (U : Terms K) : Prop :=
  ∀ E : Submodule K (Mat K), ExclusionTest E →
    ∀ I : Finset (Fin 21), (∀ i ∈ I, U i ∈ E) → I.card ≤ 7

theorem Exact21.testedSeven (h : Exact21 U V W) : TestedSeven U := by
  rintro E (hm | ha | hc)
  · exact h.orbitCapacity E hm
  · exact h.axisCapacity E ha
  · exact h.commCapacity E hc

theorem Exact21.sixSeven (h : Exact21 U V W) :
    TestedSeven U ∧ TestedSeven V ∧ TestedSeven W ∧
    TestedSeven (fun i => (U i)ᵀ) ∧ TestedSeven (fun i => (V i)ᵀ) ∧
    TestedSeven (fun i => (W i)ᵀ) :=
  ⟨h.testedSeven,h.cyclic.testedSeven,h.cyclic.cyclic.testedSeven,
    h.reflect.cyclic.testedSeven,h.reflect.testedSeven,h.reflect.cyclic.cyclic.testedSeven⟩

def RemainingEight (U V W : Terms K) (E : Submodule K (Mat K)) (I : Finset (Fin 21)) : Prop :=
  finrank K E = 4 ∧ I.card = 8 ∧ (∀ i ∈ I, U i ∈ E) ∧
  ¬ExclusionTest E ∧ finrank K (sliceSpace E) = 5 ∧ Iᶜ.card = 13 ∧
  SliceCover U V W (sliceSpace E) Iᶜ ∧
  (∀ P : (Mat K)ˣ, ∀ B C : Mat K, (P : Mat K) ∈ sliceSpace E →
    B ∈ sliceSpace E → C ∈ sliceSpace E → (crossDiff P B C).rank ≤ 2) ∧
  (∀ P Q : (Mat K)ˣ, ∀ X : Fin 5 → Mat K,
    (∀ k, (P : Mat K) * X k * (Q : Mat K) ∈ sliceSpace E) →
    (koszul X).rank ≤ 26 ∧ (TwoAxes X → (koszul X).rank ≤ 24) ∧
    (25 ≤ (koszul X).rank → ∀ i ∈ Iᶜ, ∃ k, trace (U i * ((P : Mat K) * X k * (Q : Mat K))) ≠ 0))

theorem Exact21.remainingEight (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) :
    RemainingEight U V W E I := by
  obtain ⟨h5,h13,hs⟩ := h.eight_to_thirteen E hd I hi he
  refine ⟨hd,hi,he,?_,h5,h13,hs,h.eight_comm E I he hi.ge,?_⟩
  · intro ht
    have := h.testedSeven E ht I he
    omega
  · intro P Q X hx
    have hp := hs.pull P Q
    have hX : ∀ k, X k ∈ pullSpace (sliceSpace E) P Q := hx
    refine ⟨?_, hp.twoAxes_bound h13 X hX,?_⟩
    · have hb := (koszul_rank_le_flat X).trans (hp.flat_bound X hX)
      omega
    · intro hr i hj
      obtain ⟨k,hk⟩ := hp.active X hX h13 hr i hj
      refine ⟨k,?_⟩
      rw [← Matrix.mul_assoc (U i), Matrix.trace_mul_comm _ (Q : Mat K)]
      simpa only [Matrix.mul_assoc] using hk

theorem Exact21.capFour_iff_no_remaining (h : Exact21 U V W) :
    CapFour U ↔ ¬ ∃ E I, RemainingEight U V W E I := by
  constructor
  · rintro cap ⟨E,I,hE,h8,hi,_⟩
    have := cap E hE I hi
    omega
  · intro hn
    apply h.capFour_iff.mpr
    rintro ⟨E,I,hE,h8,hi,_⟩
    exact hn ⟨E,I,h.remainingEight E hE I h8 hi⟩

end R21
