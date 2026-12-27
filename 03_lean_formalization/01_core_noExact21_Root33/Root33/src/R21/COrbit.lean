import R21.CModelsJoin

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def pullSpace (D : Submodule K (Mat K)) (P Q : (Mat K)ˣ) : Submodule K (Mat K) :=
  D.comap ((mulRightLinearMap (Fin 3) K (Q : Mat K)).comp
    (mulLeftLinearMap (Fin 3) K (P : Mat K)))

theorem SliceCover.pull (h : SliceCover U V W D J) (P Q : (Mat K)ˣ) :
    SliceCover (fun i => (Q : Mat K) * U i * (P : Mat K))
      (fun i => (↑P⁻¹ : Mat K) * V i) (fun i => W i * (↑Q⁻¹ : Mat K))
      (pullSpace D P Q) J := by
  intro A hA B
  have he := h ((P : Mat K) * A * (Q : Mat K)) hA (B * (↑P⁻¹ : Mat K))
  have hu (M : Mat K) : trace (M * ((P : Mat K) * A * (Q : Mat K))) =
      trace ((Q : Mat K) * M * (P : Mat K) * A) := by
    rw [← Matrix.mul_assoc M, Matrix.trace_mul_comm _ (Q : Mat K)]
    simp only [Matrix.mul_assoc]
  have hv (M : Mat K) : trace (M * (B * (↑P⁻¹ : Mat K))) =
      trace ((↑P⁻¹ : Mat K) * M * B) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (↑P⁻¹ : Mat K), Matrix.mul_assoc]
  calc
    B * A = (B * (↑P⁻¹ : Mat K)) * ((P : Mat K) * A * (Q : Mat K)) * (↑Q⁻¹ : Mat K) := by
      rw [← Matrix.mul_assoc (B * _), ← Matrix.mul_assoc (B * _),
        Matrix.mul_assoc B (↑P⁻¹ : Mat K), Units.inv_mul, mul_one,
        Matrix.mul_assoc (B * A), Units.mul_inv, mul_one]
    _ = _ := by
      rw [he, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hu,hv,Matrix.smul_mul]

def ModelOrbit (E : Submodule K (Mat K)) : Prop :=
  ∃ P Q : (Mat K)ˣ,
    (∀ k, (P : Mat K) * axesA K k * (Q : Mat K) ∈ sliceSpace E) ∨
    (∀ k, (P : Mat K) * axesB K k * (Q : Mat K) ∈ sliceSpace E)

def OrbitCapacity (U : Terms K) : Prop :=
  ∀ E : Submodule K (Mat K), ModelOrbit E →
    ∀ I : Finset (Fin 21), (∀ i ∈ I, U i ∈ E) → I.card ≤ 7

theorem Exact21.orbitCapacity (h : Exact21 U V W) : OrbitCapacity U := by
  rintro E ⟨P,Q,hx⟩ I hI
  by_contra! hb
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
  have hc : Sᶜ.card = 13 := by simp [Finset.card_compl, hs]
  have hp := (h.cover_compl E S (fun i hi => hI i (hS hi))).pull P Q
  rcases hx with ha | hb'
  · exact hp.excludeA hc ha
  · exact hp.excludeB hc hb'

theorem Exact21.sixOrbits (h : Exact21 U V W) :
    OrbitCapacity U ∧ OrbitCapacity V ∧ OrbitCapacity W ∧
    OrbitCapacity (fun i => (U i)ᵀ) ∧ OrbitCapacity (fun i => (V i)ᵀ) ∧
    OrbitCapacity (fun i => (W i)ᵀ) :=
  ⟨h.orbitCapacity, h.cyclic.orbitCapacity, h.cyclic.cyclic.orbitCapacity,
    h.reflect.cyclic.orbitCapacity, h.reflect.orbitCapacity, h.reflect.cyclic.cyclic.orbitCapacity⟩

end R21
