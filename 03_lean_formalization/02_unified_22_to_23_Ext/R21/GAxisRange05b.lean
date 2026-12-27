import R21.GCompressedRow

set_option autoImplicit false

namespace D4R21

open Matrix MMRank Module

/-- Three indexed generators and one generator along a second row line are
contained in the fixed row space enlarged by that extra line. -/
theorem axis_range_three {K J : Type*} [Field K] [Fintype J]
    (V : J → Matrix (Fin 3) (Fin 3) K) (P : Set J) (hP : P.ncard ≤ 3)
    (r s : Fin 3 → K) (hrs : LinearIndependent K ![r, s])
    (X Y : Matrix (Fin 3) (Fin 3) K) (hx : X ≠ 0) (hy : Y ≠ 0)
    (hXY : X ∈ Submodule.span K {Y})
    (hY : Y ∈ matricesInto (S := Fin 3) (Submodule.span K {s}))
    (h : ∀ y : Fin 3 → K, vecMulVec y r ∈ Submodule.span K (insert X (V '' P))) :
    ∀ i ∈ P, V i ∈ matricesInto (S := Fin 3) (Submodule.span K {r}) ⊔
      Submodule.span K {Y} := by
  classical
  let T : Set (Matrix (Fin 3) (Fin 3) K) := insert X (V '' P)
  let A := Submodule.span K T
  let R := matricesInto (S := Fin 3) (Submodule.span K {r})
  let L := Submodule.span K {Y}
  rw [linearIndependent_fin2] at hrs
  have hr : r ≠ 0 := by
    intro hz
    apply hrs.2 0
    change (0 : K) • s = r
    rw [zero_smul, hz]
  have hRA : R ≤ A := by
    intro B hB
    have htranspose : B.transpose ∈ fixedColumnSpace (Q := Fin 3) r :=
      (transpose_mem_matricesInto_span_iff r B.transpose).mp
        (by simpa only [transpose_transpose] using hB)
    obtain ⟨y, hy'⟩ := htranspose
    change vecMulVec r y = B.transpose at hy'
    have hBy : vecMulVec y r = B := by
      simpa only [transpose_vecMulVec, transpose_transpose] using
        congrArg Matrix.transpose hy'
    rw [← hBy]
    exact h y
  have hYout : Y ∉ R := by
    intro hYr
    apply hy
    ext i j
    have hrow : Y i ∈ Y.vecMulLinear.range := by
      rw [range_vecMulLinear]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      ((mem_matricesInto _ _).mp hYr hrow)
    obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp
      ((mem_matricesInto _ _).mp hY hrow)
    have hu0 : u = 0 := by
      by_contra hn
      apply hrs.2 (u⁻¹ * v)
      change (u⁻¹ * v) • s = r
      rw [mul_smul, hv, ← hu, inv_smul_smul₀ hn]
    rw [hu0, zero_smul] at hu
    exact congrFun hu.symm j
  have hLA : L ≤ A := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hXY
    have hc0 : c ≠ 0 := by
      intro hz
      apply hx
      rw [hz, zero_smul] at hc
      exact hc.symm
    have hXA : X ∈ A := Submodule.subset_span (Set.mem_insert X _)
    have hmem := A.smul_mem c⁻¹ hXA
    rwa [← hc, inv_smul_smul₀ hc0] at hmem
  have hdis : Disjoint R L := by
    apply Submodule.disjoint_def.mpr
    intro B hBr hBl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hBl
    by_cases hz : c = 0
    · rw [hz, zero_smul] at hc
      exact hc.symm
    · exfalso
      apply hYout
      have hmem := R.smul_mem c⁻¹ hBr
      rwa [← hc, inv_smul_smul₀ hz] at hmem
  have hRL : finrank K ↥(R ⊔ L) = 4 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq R L
    have hR : finrank K R = 3 := by
      change finrank K (matricesInto (S := Fin 3) (Submodule.span K {r})) = 3
      rw [finrank_matricesInto, Fintype.card_fin, finrank_span_singleton hr, mul_one]
    have hL : finrank K L = 1 := finrank_span_singleton hy
    rw [hdis.eq_bot, finrank_bot, add_zero, hR, hL] at hdim
    exact hdim
  have hA : finrank K A ≤ 4 := by
    letI := (Set.toFinite T).fintype
    have hspan : finrank K A ≤ T.ncard := by
      simpa only [A, Set.toFinset_card, Set.fintypeCard_eq_ncard] using
        (finrank_span_le_card (R := K) T)
    have himage : (V '' P).ncard ≤ 3 := (Set.ncard_image_le (Set.toFinite P)).trans hP
    exact hspan.trans ((Set.ncard_insert_le X (V '' P)).trans
      (Nat.add_le_add_right himage 1))
  have heq : R ⊔ L = A :=
    Submodule.eq_of_le_of_finrank_le (sup_le hRA hLA) (hA.trans_eq hRL.symm)
  intro i hi
  change V i ∈ R ⊔ L
  rw [heq]
  exact Submodule.subset_span (Set.mem_insert_of_mem X ⟨i, hi, rfl⟩)

/-- A generator from the fixed row space and an arbitrary second generator
span a subspace of the fixed row space enlarged by the second generator. -/
theorem axis_range_pair {K : Type*} [Field K]
    (r : Fin 3 → K) (X Y : Matrix (Fin 3) (Fin 3) K)
    (hX : X ∈ matricesInto (S := Fin 3) (Submodule.span K {r})) :
    Submodule.span K ({X, Y} : Set (Matrix (Fin 3) (Fin 3) K)) ≤
      matricesInto (S := Fin 3) (Submodule.span K {r}) ⊔ Submodule.span K {Y} := by
  apply Submodule.span_le.mpr
  intro B hB
  rcases Set.mem_insert_iff.mp hB with rfl | hB
  · exact Submodule.mem_sup_left hX
  · exact Submodule.mem_sup_right (Submodule.subset_span hB)

#print axioms D4R21.axis_range_three
#print axioms D4R21.axis_range_pair

end D4R21
