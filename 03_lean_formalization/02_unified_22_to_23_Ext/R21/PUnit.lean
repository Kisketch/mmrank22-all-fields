import R21.PRankOne
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem independent_in_plane (L : Submodule K (ProfileCol K)) (hl : 2 ≤ finrank K L) :
    ∃ x ∈ L, ∃ z ∈ L, LinearIndependent K ![x,z] := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hl
  have hi := hv.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  refine ⟨(v 0).val,(v 0).property,(v 1).val,(v 1).property,?_⟩
  have he : ![(v 0).val,(v 1).val] = L.subtype ∘ v := by funext i;fin_cases i <;> rfl
  rw [he];exact hi

theorem unit_or_rectangle (A : Mat K) (x y : ProfileCol K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hk : ∀ v, A *ᵥ v = 0 → y ⬝ᵥ v = 0 → v = 0)
    (E : Submodule K (Mat K))
    (hs : ∀ C ∈ E, (C*A).IsSymm)
    (hr : ∀ C ∈ E, (C * vecMulVec x y).IsSymm) :
    IsUnit A ∨ IsUnit (A + vecMulVec x y) ∨
    ∃ (H : Submodule K (ProfileCol K)) (z t : ProfileCol K),
      2 ≤ finrank K H ∧ LinearIndependent K ![z,t] ∧
      (∀ a ∈ H, vecMulVec z a ∈ traceComplement E) ∧
      (∀ a ∈ H, vecMulVec t a ∈ traceComplement E) := by
  by_cases hu : IsUnit A
  · exact Or.inl hu
  right
  have hker : A.mulVecLin.ker ≠ ⊥ := fun he =>
    hu (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp he))
  obtain ⟨w,hw,hw0⟩ := A.mulVecLin.ker.ne_bot_iff.mp hker
  change A *ᵥ w = 0 at hw
  have hyw : y ⬝ᵥ w ≠ 0 := fun h => hw0 (hk w hw h)
  by_cases hxA : x ∈ A.mulVecLin.range
  · right
    obtain ⟨b,hb⟩ := hxA
    change A *ᵥ b = x at hb
    have he (C : Mat K) (hc : C ∈ E) : C *ᵥ x = 0 := by
      have h := hr C hc
      rw [mul_vecMulVec] at h
      obtain ⟨k,hk'⟩ := exists_smul_of_cross_products_zero y (C *ᵥ x) hy (by
        intro i j
        apply sub_eq_zero.mpr
        simpa only [vecMulVec_apply,mul_comm] using h.apply i j)
      have hwc : w ᵥ* (C*A) = 0 := by
        rw [← mulVec_transpose,(hs C hc).eq,← mulVec_mulVec,hw,mulVec_zero]
      have h0 : w ⬝ᵥ (C *ᵥ x) = 0 := by
        rw [← hb,mulVec_mulVec,dotProduct_mulVec,hwc,zero_dotProduct]
      rw [hk',dotProduct_smul,dotProduct_comm,smul_eq_mul] at h0
      rw [hk',(mul_eq_zero.mp h0).resolve_right hyw,zero_smul]
    let H := Submodule.span K (Set.range ![b,w])
    have hi : LinearIndependent K ![b,w] := by
      rw [linearIndependent_fin2]
      refine ⟨hw0,fun k hh => ?_⟩
      change k • w = b at hh
      apply hx
      rw [← hb,← hh,mulVec_smul,hw,smul_zero]
    have hH : 2 ≤ finrank K H := by unfold H; rw [finrank_span_eq_card hi,Fintype.card_fin]
    have ha : 2 ≤ finrank K A.mulVecLin.range := by
      let F := coordinateHyperplane y
      have hF := finrank_coordinateHyperplane_add_one y hy
      rw [Fintype.card_fin] at hF
      let f := A.mulVecLin.domRestrict F
      have hf : Function.Injective f := by
        apply (injective_iff_map_eq_zero f).mpr
        intro v hv
        exact Subtype.ext (hk v.val hv v.property)
      have hle : f.range ≤ A.mulVecLin.range := by rintro _ ⟨v,rfl⟩;exact ⟨v.val,rfl⟩
      have hh := Submodule.finrank_mono hle
      rw [LinearMap.finrank_range_of_inj hf] at hh
      exact le_trans (show 2 ≤ finrank K (coordinateHyperplane y) by omega) hh
    obtain ⟨z,hz,t,ht,hzt⟩ := independent_in_plane _ ha
    have hband (z : ProfileCol K) (hz : z ∈ A.mulVecLin.range) (a : ProfileCol K) (ha : a ∈ H) :
        vecMulVec z a ∈ traceComplement E := by
      obtain ⟨v,hv⟩ := hz
      change A *ᵥ v = z at hv
      apply (mem_traceComplement E _).mpr
      intro C hc
      have hvan : (C*A) *ᵥ a = 0 := by
        have hle : H ≤ (C*A).mulVecLin.ker := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j,rfl⟩
          change (C*A) *ᵥ (![b,w] j) = 0
          rw [← mulVec_mulVec]
          fin_cases j
          · exact (congrArg (fun q => C *ᵥ q) hb).trans (he C hc)
          · change C *ᵥ (A *ᵥ w) = 0; rw [hw,mulVec_zero]
        exact hle ha
      rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,← hv,mulVec_mulVec,
        dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,(hs C hc).eq,hvan,zero_dotProduct]
    exact ⟨H,z,t,hH,hzt,hband z hz,hband t ht⟩
  left
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (A + vecMulVec x y).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change (A + vecMulVec x y) *ᵥ v = 0 at hv
  rw [add_mulVec,vecMulVec_mulVec,op_smul_eq_smul] at hv
  have hv' : y ⬝ᵥ v = 0 := by
    by_contra hn
    apply hxA
    have hm : (y ⬝ᵥ v) • x ∈ A.mulVecLin.range := by
      rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hv)]
      exact Submodule.neg_mem _ ⟨v,rfl⟩
    simpa only [inv_smul_smul₀ hn] using A.mulVecLin.range.smul_mem (y ⬝ᵥ v)⁻¹ hm
  rw [hv',zero_smul,add_zero] at hv
  exact hk v hv hv'

#print axioms unit_or_rectangle
end R21.Pure
