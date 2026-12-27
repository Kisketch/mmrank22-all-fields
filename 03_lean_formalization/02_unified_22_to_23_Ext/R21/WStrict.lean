import R21.WFlat
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K}

theorem delta (hr : (∑ i, (d.U i).rank) ≤ 27) (j : Fin 21)
    (hj : (d.U j).rank = 3) (i : Fin 21) (x : Col K) :
    d.U i *ᵥ (d.V j *ᵥ (d.W i *ᵥ x)) = if i = j then x else 0 := by
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hj x
  let z : Feed d := fun k => ⟨if k = j then x else 0, by
    split
    · subst k;exact ⟨y,hy⟩
    · exact Submodule.zero_mem _⟩
  have he : readOut d x (d.V j) = z := by
    apply at_limit d hr
    funext a
    rw [rec_all]
    change _ = ∑ k, (if k = j then x else (0 : Col K)) a • d.V k
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · simp
  exact congrArg Subtype.val (congrFun he i)

theorem invertible (hr : (∑ i, (d.U i).rank) ≤ 27) (i : Fin 21)
    (hi : (d.U i).rank = 3) : IsUnit (d.U i) ∧ IsUnit (d.V i) ∧ IsUnit (d.W i) := by
  have ht : d.U i * (d.V i * d.W i) = 1 := by
    ext a b
    have he : (d.U i * (d.V i * d.W i)) *ᵥ Pi.single b 1 =
        (1 : Box K) *ᵥ Pi.single b 1 := by
      rw [← mulVec_mulVec,← mulVec_mulVec,one_mulVec,delta hr i hi i,if_pos rfl]
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using congrFun he a
  have hd := congrArg Matrix.det ht
  rw [det_mul,det_mul,det_one] at hd
  have hn : (d.U i).det * ((d.V i).det * (d.W i).det) ≠ 0 := by rw [hd];exact one_ne_zero
  have hp := mul_ne_zero_iff.mp hn
  have hq := mul_ne_zero_iff.mp hp.2
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp.1),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq.1),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq.2)⟩

theorem not_tight (hr : (∑ i, (d.U i).rank) ≤ 27) (i j : Fin 21)
    (hi : (d.U i).rank = 3) (hj : (d.U j).rank = 3) (hne : i ≠ j) : False := by
  obtain ⟨hu,_,hw⟩ := invertible hr i hi
  have hv := (invertible hr j hj).2.1
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (hu.mul (hv.mul hw))
  obtain ⟨x,hx⟩ := hs (1 : Col K)
  rw [← mulVec_mulVec,← mulVec_mulVec,delta hr j hj i,if_neg hne] at hx
  exact zero_ne_one hx

end R21.W
