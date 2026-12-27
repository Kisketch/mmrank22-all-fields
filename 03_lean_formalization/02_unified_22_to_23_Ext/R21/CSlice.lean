import R21.BA
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

def slicePair : Mat K →ₗ[K] Mat K →ₗ[K] K :=
  (mulLinearMap K).flip.compr₂ (traceLinearMap (Fin 3) K K)

theorem slicePair_injective : Function.Injective (slicePair (K := K)) := by
  intro C C' h
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro N
  exact DFunLike.congr_fun h N

def sliceSpace (E : Submodule K (Mat K)) : Submodule K (Mat K) :=
  (E.map slicePair).dualCoannihilator

theorem mem_sliceSpace (E : Submodule K (Mat K)) (X : Mat K) :
    X ∈ sliceSpace E ↔ ∀ C ∈ E, trace (C * X) = 0 := by
  rw [sliceSpace, Submodule.mem_dualCoannihilator]
  constructor
  · intro h C hC
    rw [trace_mul_comm]
    exact h (slicePair C) (Submodule.mem_map_of_mem hC)
  · intro h f hf
    obtain ⟨C, hC, rfl⟩ := Submodule.mem_map.mp hf
    change trace (X * C) = 0
    rw [trace_mul_comm, h C hC]

theorem dim_sliceSpace (E : Submodule K (Mat K)) :
    finrank K E + finrank K (sliceSpace E) = 9 := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (E.map slicePair)
  rw [← (Submodule.equivMapOfInjective slicePair slicePair_injective E).finrank_eq] at h
  change finrank K E + finrank K (sliceSpace E) = finrank K (Mat K) at h
  simpa [Mat, Module.finrank_matrix] using h

def SliceCover (U V W : Terms K) (D : Submodule K (Mat K)) (J : Finset (Fin 21)) : Prop :=
  ∀ X ∈ D, ∀ B : Mat K, B * X =
    ∑ i ∈ J, (trace (U i * X) * trace (V i * B)) • W i

theorem Exact21.cover_compl {U V W : Terms K} (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (I : Finset (Fin 21)) (hI : ∀ i ∈ I, U i ∈ E) :
    SliceCover U V W (sliceSpace E) Iᶜ := by
  intro X hX B
  rw [h X B]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hi' : i ∈ I := by simpa using hi
  rw [(mem_sliceSpace E X).mp hX _ (hI i hi'), zero_mul, zero_smul]

theorem Exact21.eight_to_thirteen {U V W : Terms K} (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hE : finrank K E = 4)
    (I : Finset (Fin 21)) (hc : I.card = 8) (hI : ∀ i ∈ I, U i ∈ E) :
    finrank K (sliceSpace E) = 5 ∧ Iᶜ.card = 13 ∧ SliceCover U V W (sliceSpace E) Iᶜ := by
  have hd := dim_sliceSpace E
  exact ⟨by omega, by simp [Finset.card_compl, hc], h.cover_compl E I hI⟩

def CapFour (U : Terms K) : Prop :=
  ∀ E : Submodule K (Mat K), finrank K E = 4 →
    ∀ I : Finset (Fin 21), (∀ i ∈ I, U i ∈ E) → I.card ≤ 7

theorem Exact21.capFour_iff {U V W : Terms K} (h : Exact21 U V W) :
    CapFour U ↔ ¬ ∃ (E : Submodule K (Mat K)) (I : Finset (Fin 21)),
      finrank K E = 4 ∧ I.card = 8 ∧ (∀ i ∈ I, U i ∈ E) ∧
      finrank K (sliceSpace E) = 5 ∧ Iᶜ.card = 13 ∧ SliceCover U V W (sliceSpace E) Iᶜ := by
  constructor
  · rintro cap ⟨E,I,hE,hc,hI,_⟩
    have := cap E hE I hI
    omega
  · intro hno E hE I hI
    by_contra! hbig
    obtain ⟨J,hJ,hc⟩ := Finset.exists_subset_card_eq (show 8 ≤ I.card by omega)
    have hJ' : ∀ i ∈ J, U i ∈ E := fun i hi => hI i (hJ hi)
    exact hno ⟨E,J,hE,hc,hJ',h.eight_to_thirteen E hE J hc hJ'⟩

end R21
