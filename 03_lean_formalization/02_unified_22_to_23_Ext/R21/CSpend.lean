import R21.CClasses

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {R : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

noncomputable def activeAt (U : Terms K) (J : Finset (Fin 21)) (A : Mat K) : Finset (Fin 21) := by
  classical
  exact J.filter (fun i => trace (U i * A) ≠ 0)

theorem active_iff (i : Fin 21) (A : Mat K) :
    i ∈ activeAt U J A ↔ i ∈ J ∧ trace (U i * A) ≠ 0 := by
  classical
  exact Finset.mem_filter

def imageSpace (A : Mat K) : Submodule K (Mat K) := (mulLeftLinearMap (Fin 3) K A).range

theorem SliceCover.active_span (h : SliceCover U V W R J)
    (A : Mat K) (ha : A ∈ R) :
    imageSpace A ≤ Submodule.span K (Set.range fun i : activeAt U J A => V i) := by
  classical
  rintro _ ⟨M,rfl⟩
  change A * M ∈ _
  rw [h.left_formula ⟨A,ha⟩ M]
  apply Submodule.sum_mem
  intro i _
  by_cases he : trace (U i * A) = 0
  · have hz : slicePair (U i) A = 0 := by change trace (A * U i) = 0; rwa [trace_mul_comm]
    change (slicePair (U i) A * slicePair (W i) M) • V i ∈ _
    rw [hz,zero_mul,zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨i.val,(active_iff _ _).mpr ⟨i.property,he⟩⟩,rfl⟩

theorem image_dim (A : Mat K) (hne : A ≠ 0) (hr : A.rank ≤ 1) :
    finrank K (imageSpace A) = 3 := by
  obtain ⟨x,y,rfl⟩ := exists_vecMulVec_of_rank_le_one A hr
  have hn := mt (outerProduct_eq_zero_iff x y).mpr hne
  rw [imageSpace, ← fixedColumnSpace_eq_range_mul _ _ (fun h => hn (Or.inr h)),
    finrank_fixedColumnSpace (fun h => hn (Or.inl h)),Fintype.card_fin]

theorem SliceCover.spend (h : SliceCover U V W R J) (A : Mat K) (ha : A ∈ R)
    (hne : A ≠ 0) (hr : A.rank ≤ 1) :
    3 ≤ (activeAt U J A).card ∧ ((activeAt U J A).card = 3 →
      ∀ i ∈ activeAt U J A, V i ∈ imageSpace A) := by
  let S := activeAt U J A
  let H := Submodule.span K (Set.range fun i : S => V i)
  have hm : imageSpace A ≤ H := h.active_span A ha
  have hl := Submodule.finrank_mono hm
  rw [image_dim A hne hr] at hl
  have hu : finrank K H ≤ S.card := by
    rw [← Fintype.card_coe]
    exact finrank_range_le_card (R := K) (fun i : S => V i)
  refine ⟨hl.trans hu,?_⟩
  intro hc i hi
  have he := Submodule.eq_of_le_of_finrank_eq hm
    ((image_dim A hne hr).trans (Nat.le_antisymm hl (hu.trans_eq hc)))
  rw [he]
  exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem image_eq_of_mem (A M : Mat K) (ha : A ≠ 0) (hr : A.rank ≤ 1) (hm : M ≠ 0)
    (he : M ∈ imageSpace A) : imageSpace M = imageSpace A := by
  obtain ⟨B,rfl⟩ := he
  change imageSpace (A * B) = imageSpace A
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨D,rfl⟩
    exact ⟨B * D,(Matrix.mul_assoc A B D).symm⟩
  · change A * B ≠ 0 at hm
    have hAB : (A * B).rank ≤ 1 := (Matrix.rank_mul_le_left A B).trans hr
    rw [image_dim (A * B) hm hAB,image_dim A ha hr]

end R21
