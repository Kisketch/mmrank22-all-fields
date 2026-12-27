import R21.WRight
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

theorem full_rows [IsAlgClosed K] : f.hrange = ⊤ := by
  by_contra hn
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at hl
  have hne : coordinateOrthogonal f.hrange ≠ ⊥ := by
    intro he
    have hh := finrank_coordinateOrthogonal f.hrange
    rw [he,finrank_bot,Fintype.card_fin] at hh
    exact hl.not_ge (Nat.le_of_sub_eq_zero hh.symm)
  obtain ⟨s,hs,hs0⟩ := (coordinateOrthogonal f.hrange).ne_bot_iff.mp hne
  obtain ⟨w,hw,hws⟩ := f.hits s hs0
  exact hws (hs (f.row w) (Submodule.mem_map_of_mem hw))

theorem dims [IsAlgClosed K] (hb : Bounds d) :
    finrank K f.S = 5 ∧ finrank K f.nullRow = 4 := by
  have hg := f.row_dim
  rw [f.full_rows,finrank_top,Module.finrank_pi,Fintype.card_fin] at hg
  have hh := f.double
  rw [f.two hb] at hh
  have he := f.size.2
  omega

theorem all_code [IsAlgClosed K] (hb : Bounds d) : f.S = code d η := by
  have hl : f.S ≤ code d η := fun v hv => ((f.exactA v).mp hv).1
  exact Submodule.eq_of_le_of_finrank_eq hl ((f.dims hb).1.trans f.five.dimE.symm)

theorem total [IsAlgClosed K] (hb : Bounds d) : f.J = G d η := by
  apply Set.Subset.antisymm f.small
  rintro j ⟨b,hb',hne⟩
  have hm : b ∈ f.S := by
    rw [f.all_code hb]
    exact le_mul_of_one_mem _ _ f.five.one hb'
  by_contra hn
  exact hne (f.onS b hm j hn)

theorem visible₂ [IsAlgClosed K] (hb : Bounds d) (j : Fin 21) (hj : j ∈ f.J) :
    Active f.nullRow j := by
  by_contra hn
  let Y := (cut f.S₂ j).map f.row
  have hsub : Y < f.hrange := by
    refine lt_of_le_not_ge (Submodule.map_mono (show cut f.S₂ j ≤ f.S₂ from inf_le_left)) ?_
    intro hy
    obtain ⟨b,hb',hne⟩ := f.small hj
    have hm : b ∈ f.S₂ := by
      apply stay
      apply stay
      rw [f.all_code hb]
      exact le_mul_of_one_mem _ _ f.five.one hb'
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp (hy (Submodule.mem_map_of_mem hm))
    exact hn ⟨b-w,⟨f.S₂.sub_mem hm hw.1,LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩,
      by simpa [show w j = 0 from hw.2] using hne⟩
  have ht := Submodule.finrank_lt_finrank_of_lt hsub
  rw [f.full_rows,finrank_top,Module.finrank_pi,Fintype.card_fin] at ht
  have hz : coordinateOrthogonal Y ≠ ⊥ := by
    intro e
    have hh := finrank_coordinateOrthogonal Y
    rw [e,finrank_bot,Fintype.card_fin] at hh
    exact ht.not_ge (Nat.le_of_sub_eq_zero hh.symm)
  obtain ⟨s,hs,hs0⟩ := (coordinateOrthogonal Y).ne_bot_iff.mp hz
  let v := d.U j *ᵥ η
  have hv : v ≠ 0 := by
    intro e
    have hh := f.rows j hj
    change vecMulVec v _ = d.U j at hh
    rw [e] at hh
    exact (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl j).1 (by simpa using hh.symm)
  have hl := f.five.no_pure_plane s hs0 (coordinateHyperplane v) (by
    intro u hu
    apply (mem_traceComplement _ _).mpr
    intro C hc
    rw [f.trace_read]
    have hC : d.toCoefficients.gamma C ∈ f.S := by rw [f.all_code hb];exact hc
    obtain ⟨a,ha,he⟩ := f.represent _ hC _ (read_mem d η u)
    have hm : d.toCoefficients.alpha (vecMulVec η u) j = 0 := by
      rw [← hyperplaneInput_val,Coefficients.alpha_hyperplaneInput_apply,dotProduct_comm]
      exact hu
    have hje := congrFun he j
    rw [Pi.mul_apply,Pi.mul_apply,hm,mul_zero] at hje
    have haj : a j = 0 := (mul_eq_zero.mp hje).resolve_right (f.unit j hj)
    rw [← he]
    exact hs (f.row a) ⟨a,⟨ha,haj⟩,rfl⟩)
  have hh := finrank_coordinateHyperplane_add_one v hv
  rw [Fintype.card_fin] at hh
  exact (show ¬ (3 : ℕ) ≤ 2 by decide) (hh.ge.trans (Nat.add_le_add_right hl 1))
end Frame
end R21.W
