import R21.WZero
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

abbrev Box (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Feed (d : Full K) := (i : Fin 21) → (d.U i).mulVecLin.range

noncomputable def assemble (d : Full K) : Feed d →ₗ[K] (Fin 3 → Box K) where
  toFun z a := ∑ i, (z i).val a • d.V i
  map_add' := by intro x y; funext a; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro t x; funext a; simp [Finset.smul_sum,smul_smul]

noncomputable def readOut (d : Full K) (x : Col K) (Y : Box K) : Feed d :=
  fun i => ⟨d.U i *ᵥ (Y *ᵥ (d.W i *ᵥ x)),_,rfl⟩

theorem rec_one (d : Full K) (x y z : Col K) (a : Fin 3) :
    assemble d (readOut d x (vecMulVec y z)) a = x a • vecMulVec y z := by
  have h := d.rotate.rotate.exact_formula (vecMulVec x z) (vecMulVec y (Pi.single a 1))
  change vecMulVec y (Pi.single a 1) * vecMulVec x z =
    ∑ i, (trace (d.W i * vecMulVec x z) *
      trace (d.U i * vecMulVec y (Pi.single a 1))) • d.V i at h
  rw [vecMulVec_mul_vecMulVec] at h
  simp only [single_dotProduct,one_mul,mul_vecMulVec,trace_vecMulVec,
    dotProduct_single_one] at h
  change (∑ i, ((readOut d x (vecMulVec y z)) i).val a • d.V i) = _
  have hv : vecMulVec y (x a • z) = x a • vecMulVec y z := by
    ext j k
    simp [vecMulVec_apply,mul_left_comm]
  rw [← hv,h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [readOut,vecMulVec_mulVec,op_smul_eq_smul,mulVec_smul,Pi.smul_apply,smul_eq_mul,dotProduct_comm]

theorem rec_all (d : Full K) (x : Col K) (Y : Box K) (a : Fin 3) :
    assemble d (readOut d x Y) a = x a • Y := by
  have he : (∑ i, vecMulVec (Pi.single i (1:K)) (Y i)) = Y := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  have hr : readOut d x Y = ∑ i, readOut d x (vecMulVec (Pi.single i 1) (Y i)) := by
    funext j
    apply Subtype.ext
    rw [Finset.sum_apply,Submodule.coe_sum]
    change d.U j *ᵥ (Y *ᵥ (d.W j *ᵥ x)) =
      ∑ i, d.U j *ᵥ (vecMulVec (Pi.single i 1) (Y i) *ᵥ (d.W j *ᵥ x))
    rw [← Matrix.mulVec_sum,← Matrix.sum_mulVec,he]
  rw [hr,map_sum,Finset.sum_apply]
  simp only [rec_one,← Finset.smul_sum,he]

theorem onto (d : Full K) : Function.Surjective (assemble d) := by
  intro Y
  refine ⟨∑ a, readOut d (Pi.single a 1) (Y a),?_⟩
  funext i
  rw [map_sum,Finset.sum_apply]
  simp [rec_all,Pi.single_apply]

theorem dimFeed (d : Full K) : finrank K (Feed d) = ∑ i, (d.U i).rank := by
  simp [Feed,Module.finrank_pi_fintype,Matrix.finrank_range_mulVecLin]

theorem at_limit (d : Full K) (hr : (∑ i, (d.U i).rank) ≤ 27) :
    Function.Injective (assemble d) := by
  have hn := (assemble d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto d),finrank_top,dimFeed] at hn
  have hd : finrank K (Fin 3 → Box K) = 27 := by
    simp [Box,Module.finrank_pi_fintype,Module.finrank_matrix]
  rw [hd] at hn
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end R21.W
