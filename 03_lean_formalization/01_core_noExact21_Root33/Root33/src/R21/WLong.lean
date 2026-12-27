import R21.WPlateau
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {i : Fin 21}

theorem Five.long [IsAlgClosed K] (h : Five d η) (hp : PureOn d η)
    (s : Slice (M d η) (D d η) i) : s.Long := by
  by_contra hn
  obtain ⟨T,hl,ht,he⟩ := s.plateau hn
  let A := M d η
  let P := A * cut (D d η) i
  have h4 : finrank K P = 4 := s.four
  have h3 : finrank K (D d η) = 3 := h.dimD
  have hpc : P ≤ code d η := by
    change M d η * cut (D d η) i ≤ _
    rw [s.slice_eq]
    exact inf_le_left
  have hlt : P < A * P := by
    refine lt_of_le_not_ge (le_mul_of_one_mem _ _ h.one) ?_
    intro hw
    have hsub : P ≤ D d η := (mul_le_iff_le_conductor _ _ _).mp
      (hw.trans (hpc.trans
        (mul_conductor_le _ _)))
    have hle := Submodule.finrank_mono hsub
    omega
  have hhi := Submodule.finrank_lt_finrank_of_lt hlt
  have hle : A * P ≤ T := by
    apply Submodule.mul_le.mpr
    intro m hm v hv
    exact he.le (Submodule.mul_mem_mul hm (hl hv))
  have heq : A * P = T := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (by omega))
  have hne : T ≤ nextCode d η := by
    rw [← heq]
    apply Submodule.mul_le.mpr
    intro m hm v hv
    exact Submodule.mul_mem_mul hm (hpc hv)
  have hco : T ≤ code d η := by
    have hcl : T ≤ closed d η := (mul_le_iff_le_conductor _ _ _).mp (he.le.trans hne)
    exact hcl.trans (h.closure hp).le
  have hsub : T ≤ D d η := (mul_le_iff_le_conductor _ _ _).mp
    (he.le.trans (hco.trans (mul_conductor_le _ _)))
  have hf : P ≤ T := hl
  have hx := Submodule.finrank_mono (hf.trans hsub)
  omega

theorem Five.shape [IsAlgClosed K] (h : Five d η) (hp : PureOn d η)
    (s : Slice (M d η) (D d η) i) :
    (∀ j ∈ G d η, s.y j ^ 2 = s.x j * s.z j) ∨
    ∃ u ∈ D d η, IsPointWord (M d η) u ∧ u i ≠ 0 ∧
      ∀ j, u j ≠ 0 ↔ Active (D d η) j ∧ ¬ Active (cut (D d η) i) j := by
  by_cases hc : s.conic
  · exact Or.inl (s.all_conic hc)
  · exact Or.inr (s.split_word (h.long hp s) hc)

end R21.W
