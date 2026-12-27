import R21.EXKill
set_option autoImplicit false
set_option maxHeartbeats 220000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {S : Submodule K (Box K)}

theorem singular_pair [IsAlgClosed K] {X : Type*} [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (f : S →ₗ[K] X) (hd : finrank K S = 4)
    (hkill : ∀ T : S, f T = 0 → ¬ IsUnit T.val → T = 0) : 3 ≤ finrank K X := by
  have hh : finrank K f.ker ≤ 1 := by
    by_cases hz : f.ker = ⊥
    · rw [hz,finrank_bot];decide
    obtain ⟨a,ha,ha0⟩ := f.ker.ne_bot_iff.mp hz
    have hl : f.ker ≤ K ∙ a := by
      intro b hb
      obtain ⟨x,y,hxy,hn⟩ := choose_singular a.val b.val
      have he : x • a + y • b = 0 := hkill _
        (LinearMap.mem_ker.mp (f.ker.add_mem (f.ker.smul_mem x ha) (f.ker.smul_mem y hb))) hn
      have hy : y ≠ 0 := by
        intro h
        rw [h,zero_smul,add_zero] at he
        exact (hxy.resolve_right (not_not.mpr h)) ((smul_eq_zero.mp he).resolve_right ha0)
      have hmem : y • b ∈ K ∙ a := by
        rw [eq_neg_of_add_eq_zero_right he]
        exact Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨x,rfl⟩)
      simpa only [inv_smul_smul₀ hy] using (K ∙ a).smul_mem y⁻¹ hmem
    exact (Submodule.finrank_mono hl).trans (finrank_span_singleton ha0).le
  have hr := f.finrank_range_add_finrank_ker
  have hu := Submodule.finrank_le f.range
  omega

private theorem mapsRank (k X Y : Type*) [Field k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (W : Submodule k (Box k)) [IsAlgClosed k] (g : W →ₗ[k] (X →ₗ[k] Y)) (hd : finrank k W = 4)
    (h : ∀ T : W, g T = 0 → ¬ IsUnit T.val → T = 0) :
    3 ≤ finrank k X * finrank k Y := by
  rw [← Module.finrank_linearMap]
  exact singular_pair g hd h

theorem core_rank [IsAlgClosed K] (ht : ∀ x, Tied d S x) (hd : finrank K S = 4)
    (i : Fin 21) (hi : ¬ IsUnit (d.U i)) (Z : Box K) (hz : Z ∈ S) (hn : sand d i Z ≠ 0) :
    3 ≤ (d.U i).rank * (d.V i).rank := by
  let A := (d.U i).mulVecLin.range
  let B := (d.V i).mulVecLin.range
  let g : S →ₗ[K] (A →ₗ[K] B) := {
    toFun T := {
      toFun u := ⟨d.V i *ᵥ (T.val *ᵥ u.val),_,rfl⟩
      map_add' := by intros;apply Subtype.ext;simp only [Submodule.coe_add,mulVec_add]
      map_smul' := by intros;apply Subtype.ext;simp only [Submodule.coe_smul,mulVec_smul,RingHom.id_apply] }
    map_add' := by intros;apply LinearMap.ext;intro v;apply Subtype.ext;simp only
      [LinearMap.add_apply,Submodule.coe_add,add_mulVec,mulVec_add];rfl
    map_smul' := by intros;apply LinearMap.ext;intro v;apply Subtype.ext;simp only
      [LinearMap.smul_apply,Submodule.coe_smul,smul_mulVec,mulVec_smul,RingHom.id_apply];rfl }
  have hg : 3 ≤ finrank K A * finrank K B := by
    refine mapsRank K A B S g hd ?_
    intro T hT hs
    apply Subtype.ext
    apply kill_singular ht i hi Z hz hn T.val T.property hs
    ext a b
    have hh := DFunLike.congr_fun hT (⟨_,Pi.single b 1,rfl⟩ : A)
    have he : sand d i T.val *ᵥ Pi.single b 1 = 0 := by
      rw [sandwich]
      exact congrArg Subtype.val hh
    rw [Matrix.mulVec_single_one] at he
    exact congrFun he a
  unfold A B at hg
  rwa [Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin] at hg

theorem sand_inj [IsAlgClosed K] (ht : ∀ x, Tied d S x) (hd : finrank K S = 4)
    (i : Fin 21) (hi : ¬ IsUnit (d.U i)) (Z : Box K) (hz : Z ∈ S) (hn : sand d i Z ≠ 0)
    (T : Box K) (hT : T ∈ S) (hh : sand d i T = 0) : T = 0 := by
  by_cases hu : IsUnit T
  · have hl : (T * d.U i).mulVecLin.range ≤ (d.V i).mulVecLin.ker := by
      rintro _ ⟨y,rfl⟩
      change d.V i *ᵥ ((T * d.U i) *ᵥ y) = 0
      rw [mulVec_mulVec,← Matrix.mul_assoc,show d.V i * T * d.U i = 0 from hh,zero_mulVec]
    have hs := Submodule.finrank_mono hl
    rw [Matrix.finrank_range_mulVecLin,Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu)] at hs
    have hf := (d.V i).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at hf
    have he := core_rank ht hd i hi Z hz hn
    have hle : (d.U i).rank ≤ 2 := sing_rank hi
    rcases (show (d.U i).rank = 0 ∨ (d.U i).rank = 1 ∨ (d.U i).rank = 2 by omega) with h|h|h <;>
      rw [h] at he <;> omega
  exact kill_singular ht i hi Z hz hn T hT hu hh
end R21.W
