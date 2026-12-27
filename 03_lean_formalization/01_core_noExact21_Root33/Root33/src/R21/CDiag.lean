import R21.CTriple

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {T : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

abbrev axisUnit (K : Type u) [Field K] (i : Fin 3) : Mat K := Matrix.single i i 1

theorem SimpleTriple.axes (h : SimpleTriple T) :
    ∃ P Q : (Mat K)ˣ, ∀ i, axisUnit K i ∈ pullSpace T P Q := by
  classical
  obtain ⟨A,ha,hr,hu⟩ := h
  choose x y he using fun i => exists_vecMulVec_of_rank_le_one (A i) (hr i)
  let X : Mat K := Matrix.of fun r i => x i r
  let Y : Mat K := Matrix.of fun i c => y i c
  have hxy : X * Y = ∑ i, A i := by
    ext r c
    simp only [Matrix.mul_apply,X,Y,Matrix.of_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he]
    rfl
  have hm : IsUnit (X * Y) := by rwa [hxy]
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at hm
  rw [isUnit_iff_ne_zero,mul_ne_zero_iff] at hm
  have hx : IsUnit X := by rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]; exact hm.1
  have hy : IsUnit Y := by rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]; exact hm.2
  refine ⟨hx.unit,hy.unit,?_⟩
  intro i
  change X * Matrix.single i i 1 * Y ∈ T
  have hh : X * Matrix.single i i 1 * Y = A i := by
    rw [← he]
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [X,Y,vecMulVec]
    · intro j _ hj
      rw [Matrix.mul_single_apply_of_ne (1 : K) i i r j hj X,zero_mul]
    · simp
  rw [hh]
  exact ha i

def diagSpace (K : Type u) [Field K] : Submodule K (Mat K) :=
  Submodule.span K (Set.range (axisUnit K))

theorem axis_independent : LinearIndependent K (axisUnit K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have e := congrArg (fun M : Mat K => M i i) ha
  simpa [Matrix.sum_apply,axisUnit,Matrix.single_apply] using e

theorem diag_dim : finrank K (diagSpace K) = 3 := by
  rw [diagSpace,finrank_span_eq_card axis_independent,Fintype.card_fin]

theorem diag_mem (A : Mat K) : A ∈ diagSpace K ↔ ∀ i j, i ≠ j → A i j = 0 := by
  constructor
  · intro ha i j hij
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      simp [axisUnit,Matrix.single_apply]
      grind
    | zero => rfl
    | add A B _ _ ha hb => simp [ha,hb]
    | smul c A _ ha => simp [ha]
  · intro h
    have he : A = ∑ i, A i i • axisUnit K i := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [Matrix.sum_apply,axisUnit,Matrix.single_apply]
      · simp [h i j hij,Matrix.sum_apply,axisUnit,Matrix.single_apply,ite_and,hij,Ne.symm hij]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))

theorem SliceCover.diagonalized [IsAlgClosed K] (h : SliceCover U V W T J)
    (hc : J.card ≤ 11) (hs : FullSides T) (ht : finrank K T = 3) :
    ∃ P Q : (Mat K)ˣ, pullSpace T P Q = diagSpace K := by
  obtain ⟨P,Q,hm⟩ := (h.triple hc hs ht).axes
  refine ⟨P,Q,Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  · rw [pull_dim,diag_dim,ht]

end R21
