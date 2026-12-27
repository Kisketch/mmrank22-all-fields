import R21.WAvoid
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J]

theorem spectral_bound (A : Box K) (u : J → K)
    (h : ∀ j, ¬ IsUnit (u j • (1 : Box K) - A)) :
    (Set.range u).ncard ≤ 3 := by
  let f : Module.End K (Col K) := A.mulVecLin
  have hx (a : Set.range u) : ∃ x : Col K, f.HasEigenvector a.val x := by
    rcases a with ⟨_,⟨i,rfl⟩⟩
    have hn : ¬ Function.Injective ((u i • (1 : Box K) - A).mulVec) :=
      mt Matrix.mulVec_injective_iff_isUnit.mp (h i)
    have hk : (u i • (1 : Box K) - A).mulVecLin.ker ≠ ⊥ :=
      fun hh => hn (LinearMap.ker_eq_bot.mp hh)
    obtain ⟨x,hx,hxn⟩ := (u i • (1 : Box K) - A).mulVecLin.ker.ne_bot_iff.mp hk
    change (u i • (1 : Box K) - A) *ᵥ x = 0 at hx
    rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hx
    exact ⟨x,Module.End.mem_eigenspace_iff.mpr hx.symm,hxn⟩
  choose x hx' using hx
  letI := (Set.finite_range u).fintype
  have hl := Module.End.eigenvectors_linearIndependent f _ x hx'
  have hd := hl.fintype_card_le_finrank
  rw [Set.fintypeCard_eq_ncard] at hd
  simpa [Col] using hd

theorem choose_singular [IsAlgClosed K] (A B : Box K) :
    ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ ¬ IsUnit (x • A + y • B) := by
  by_cases ha : IsUnit A
  · let T := (ha.unit.inv * B).mulVecLin
    obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
    refine ⟨-t,1,Or.inr one_ne_zero,?_⟩
    intro hu
    apply hv.2
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    have he : (ha.unit.inv * B) *ᵥ v = t • v := hv.apply_eq_smul
    have he' := congrArg (A *ᵥ ·) he
    rw [mulVec_mulVec,← Matrix.mul_assoc,show A * ha.unit.inv = 1 from ha.unit.val_inv,
      Matrix.one_mul,mulVec_smul] at he'
    rw [mulVec_zero,add_mulVec,one_smul,smul_mulVec,he',neg_smul,neg_add_cancel]
  · exact ⟨1,0,Or.inl one_ne_zero,by simpa using ha⟩

end R21.W
