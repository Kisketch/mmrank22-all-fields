import R21.CFull
import R21.CFields
import R21.CRow

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def OneRead (T : Submodule K (Mat K)) : Prop :=
  ∃ (S : Submodule K (Mat K)) (v : Fin 3 → K) (P : Mat K),
    S ≤ T ∧ 3 ≤ finrank K S ∧ (∀ A ∈ S, A *ᵥ v = 0) ∧ P ∈ T ∧ P *ᵥ v ≠ 0

def WholeRow (T : Submodule K (Mat K)) : Prop :=
  ∃ p : Fin 3 → K, p ≠ 0 ∧ ∀ q, vecMulVec p q ∈ T

def FourGap (D : Submodule K (Mat K)) : Prop :=
  ∃ (T : Submodule K (Mat K)) (A B C : Terms K) (S : Finset (Fin 21)),
    T ≤ D ∧ finrank K T = 4 ∧ ¬CornerFour T ∧ SliceCover A B C T S ∧
    10 ≤ S.card ∧ S.card ≤ 11 ∧ ¬OneRead T ∧ ¬OneRead (transposeSpace T) ∧
    (∀ P : (Mat K)ˣ, ∀ M N : Mat K, (P : Mat K) ∈ T → M ∈ T → N ∈ T →
      (crossDiff P M N).rank ≤ 1) ∧
    (FullSides T → ∃ X ∈ T, 3 ≤ X.rank)

theorem four_split [Infinite K] (D : Submodule K (Mat K)) :
    FourLower D ∨ FourGap D := by
  classical
  by_cases h : FourLower D
  · exact Or.inl h
  right
  unfold FourLower at h
  push Not at h
  obtain ⟨T,ht,hd,hn,A,B,C,S,hcov,hs⟩ := h
  have hl := hcov.dim_plus_six (by omega)
  refine ⟨T,A,B,C,S,ht,hd,hn,hcov,by omega,by omega,?_,?_,?_,?_⟩
  · rintro ⟨F,v,P,hf,h3,hz,hp,he⟩
    have := hcov.four_with_read F hf v hz P hp he h3
    omega
  · rintro ⟨F,v,P,hf,h3,hz,hp,he⟩
    have := hcov.dual.four_with_read F hf v hz P hp he h3
    omega
  · intro P M N hp hm hn'
    have := hcov.commutator_bound P M N hp hm hn'
    omega
  · intro hfull
    by_contra! hz
    have := hcov.singular_lower hfull (fun X hx => by have := hz X hx; omega)
    omega

def AllReads (D : Submodule K (Mat K)) : Prop :=
  ∀ v : Fin 3 → K, v ≠ 0 →
    2 ≤ finrank K (evalOn D v).range ∧
    2 ≤ finrank K (evalOn (transposeSpace D) v).range

theorem allReads_full (h : AllReads D) : FullSides D := by
  have base (T : Submodule K (Mat K))
      (hr : ∀ v : Fin 3 → K, v ≠ 0 → 2 ≤ finrank K (evalOn T v).range)
      (C : Mat K) (hc : ∀ A ∈ T, A * C = 0) : C = 0 := by
    by_contra hn
    have ht : C.transpose ≠ 0 := by simpa using hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    have hd := hr (C.transpose i) hi
    have hz : evalOn T (C.transpose i) = 0 := by
      apply LinearMap.ext
      intro A
      funext j
      change (A.val * C) j i = 0
      rw [hc A.val A.property]
      rfl
    rw [hz,LinearMap.range_zero,finrank_bot] at hd
    omega
  constructor
  · intro B hb
    have ht := base (transposeSpace D) (fun v hv => (h v hv).2) Bᵀ (by
      intro A ha
      have he := congrArg Matrix.transpose (hb Aᵀ ha)
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using he)
    simpa using ht
  · exact base D (fun v hv => (h v hv).1)

theorem SliceCover.no_rows (h : SliceCover U V W D J) (hc : J.card = 13) (hr : AllReads D) :
    ¬WholeRow D ∧ ¬WholeRow (transposeSpace D) := by
  constructor
  · rintro ⟨p,hp,hq⟩
    have := h.whole_row (allReads_full hr) p hp hq
    omega
  · rintro ⟨p,hp,hq⟩
    have hd : AllReads (transposeSpace D) := by
      intro v hv
      rw [trans_twice]
      exact (hr v hv).symm
    have := h.dual.whole_row (allReads_full hd) p hp hq
    omega

def FiveGap (D : Submodule K (Mat K)) : Prop :=
  FourLower D ∧ AllReads D ∧ FullSides D ∧ ¬WholeRow D ∧ ¬WholeRow (transposeSpace D)

def CObstruction (U V W : Terms K) (E : Submodule K (Mat K)) (I : Finset (Fin 21)) : Prop :=
  RemainingEight U V W E I ∧ NoCorner (sliceSpace E) ∧
    (FourGap (sliceSpace E) ∨ FiveGap (sliceSpace E))

theorem Exact21.obstruction [Infinite K] (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) :
    CObstruction U V W E I := by
  obtain ⟨hrem,hn,hread⟩ := h.open_eight E hd I hi he
  refine ⟨hrem,hn,?_⟩
  rcases four_split (sliceSpace E) with h4 | gap
  · have hr := hread h4
    obtain ⟨_,hc,hs⟩ := h.eight_to_thirteen E hd I hi he
    exact Or.inr ⟨h4,hr,allReads_full hr,hs.no_rows hc hr⟩
  · exact Or.inl gap

theorem Exact21.cap_iff_no_obstruction [Infinite K] (h : Exact21 U V W) :
    CapFour U ↔ ¬ ∃ E I, CObstruction U V W E I := by
  constructor
  · rintro hcap ⟨E,I,hr,_⟩
    exact h.capFour_iff_no_remaining.mp hcap ⟨E,I,hr⟩
  · intro hn
    apply h.capFour_iff.mpr
    rintro ⟨E,I,hd,hi,he,_⟩
    exact hn ⟨E,I,h.obstruction E hd I hi he⟩

theorem Exact21.cap_of_no_closure_obstruction (h : Exact21 U V W)
    (hn : ¬ ∃ E I, CObstruction (extendTerms (algebraMap K (AlgebraicClosure K)) U)
      (extendTerms (algebraMap K (AlgebraicClosure K)) V)
      (extendTerms (algebraMap K (AlgebraicClosure K)) W) E I) : CapFour U := by
  let f := algebraMap K (AlgebraicClosure K)
  exact CapFour.descend f ((h.extend f).cap_iff_no_obstruction.mpr hn)

end R21
