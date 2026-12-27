import MMRank.FixedColumnTransport
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

namespace D4R21

open Matrix MMRank Module

/-- Two indexed generators and one additional generator fill the fixed row space
when their span contains every outer product with the given nonzero row. -/
theorem axis_three_line {K J : Type*} [Field K]
    (V : J → Matrix (Fin 3) (Fin 3) K) (P : Set J)
    (hP : P.Finite) (hcard : P.ncard = 2)
    (X : Matrix (Fin 3) (Fin 3) K) (r : Fin 3 → K) (hr : r ≠ 0)
    (h : ∀ y : Fin 3 → K, vecMulVec y r ∈ Submodule.span K (insert X (V '' P))) :
    Submodule.span K (insert X (V '' P)) =
        matricesInto (S := Fin 3) (Submodule.span K {r}) ∧
      X ≠ 0 ∧ ∀ i ∈ P, V i ∈ matricesInto (S := Fin 3) (Submodule.span K {r}) := by
  classical
  let generators : Set (Matrix (Fin 3) (Fin 3) K) := insert X (V '' P)
  let A := Submodule.span K generators
  let R := matricesInto (S := Fin 3) (Submodule.span K {r})
  have hle : R ≤ A := by
    intro B hB
    have htranspose : B.transpose ∈ fixedColumnSpace (Q := Fin 3) r :=
      (transpose_mem_matricesInto_span_iff r B.transpose).mp
        (by simpa only [transpose_transpose] using hB)
    obtain ⟨y, hy⟩ := htranspose
    change vecMulVec r y = B.transpose at hy
    have hBy : vecMulVec y r = B := by
      simpa only [transpose_vecMulVec, transpose_transpose] using
        congrArg Matrix.transpose hy
    rw [← hBy]
    exact h y
  have hR : finrank K R = 3 := by
    change finrank K (matricesInto (S := Fin 3) (Submodule.span K {r})) = 3
    rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hr, mul_one]
  have hImageFinite : (V '' P).Finite := hP.image V
  have hImage : (V '' P).ncard ≤ 2 :=
    (Set.ncard_image_le hP).trans_eq hcard
  have spanBound (T : Set (Matrix (Fin 3) (Fin 3) K)) (hT : T.Finite) :
      finrank K (Submodule.span K T) ≤ T.ncard := by
    letI := hT.fintype
    simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
      (finrank_span_le_card (R := K) T)
  have hA : finrank K A ≤ 3 :=
    (spanBound generators (hImageFinite.insert X)).trans
      ((Set.ncard_insert_le X (V '' P)).trans
        (Nat.add_le_add_right hImage 1))
  have heq : R = A := Submodule.eq_of_le_of_finrank_le hle (hA.trans_eq hR.symm)
  have hX : X ≠ 0 := by
    intro hzero
    have hdrop : A ≤ Submodule.span K (V '' P) := by
      apply Submodule.span_le.mpr
      intro B hB
      rcases Set.mem_insert_iff.mp hB with rfl | hB
      · rw [hzero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span hB
    have hsmall := (Submodule.finrank_mono (hle.trans hdrop)).trans
      ((spanBound (V '' P) hImageFinite).trans hImage)
    rw [hR] at hsmall
    omega
  refine ⟨heq.symm, hX, ?_⟩
  intro i hi
  change V i ∈ R
  rw [heq]
  exact Submodule.subset_span (Set.mem_insert_of_mem X ⟨i, hi, rfl⟩)

#print axioms D4R21.axis_three_line

end D4R21