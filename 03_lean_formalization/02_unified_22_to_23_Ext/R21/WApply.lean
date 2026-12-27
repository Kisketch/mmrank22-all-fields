import R21.WStages
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

namespace Frame
variable (f : Frame d η)
noncomputable def u₀ := Classical.choose (read_exists f.five.good.1 f.five.one)
noncomputable def v₀ := Classical.choose (exists_dotProduct_eq_one η f.five.good.1)
theorem hu : d.toCoefficients.alpha (vecMulVec η f.u₀) = 1 :=
  Classical.choose_spec (read_exists f.five.good.1 f.five.one)
theorem hv : f.v₀ ⬝ᵥ η = 1 := Classical.choose_spec (exists_dotProduct_eq_one η f.five.good.1)

noncomputable def r : Col K →ₗ[K] Word K where
  toFun y := d.toCoefficients.alpha (vecMulVec y f.u₀)
  map_add' := by intros;rw [add_vecMulVec,map_add]
  map_smul' := by intros;rw [smul_vecMulVec,map_smul];rfl

theorem unit_r : f.r η = 1 := f.hu

noncomputable def readV (d : Full K) := Fintype.linearCombination K d.V

noncomputable def row : Word K →ₗ[K] Col K where
  toFun w := f.v₀ ᵥ* readV d (w * f.x)
  map_add' := by intros;rw [add_mul,map_add,vecMul_add]
  map_smul' := by intros;rw [smul_mul_assoc,map_smul,vecMul_smul];rfl

theorem readScalar (s : Col K) (b : Word K) (hb : b ∈ nextCode d η) :
      ∃ k : K, ∀ y, decode d y b (vecMulVec s f.u₀) = k • y := by
    refine Submodule.mul_induction_on hb ?_ ?_
    · intro m hm a ha
      obtain ⟨t,rfl⟩ := read_exists f.five.good.1 hm
      obtain ⟨k,hk⟩ := decode_code d η a ha (vecMulVec s t)
      refine ⟨k,?_⟩
      intro y
      rw [← hk]
      simp only [decode,Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ G d η
      · rw [f.pureU.flip_read f.u₀ t y s i hi f.hu,Pi.mul_apply,smul_smul,mul_comm]
      · have hz : a i = 0 := keep f.five a
          (mem_conductor.mpr (fun _ hm' => Submodule.mul_mem_mul hm' ha)) i hi
        rw [Pi.mul_apply,hz,mul_zero,zero_smul,zero_smul]
    · rintro a b ⟨k,hk⟩ ⟨l,hl⟩
      exact ⟨k+l,fun y => by rw [map_add,LinearMap.add_apply,hk,hl,add_smul]⟩


theorem basic_read (w : Word K) (y s : Col K) :
    decode d y w (vecMulVec s f.u₀) = (readV d (w * f.r y)) *ᵥ s := by
  simp only [decode,readV,Fintype.linearCombination_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro j _
  have hr : f.r y j = f.u₀ ⬝ᵥ (d.U j *ᵥ y) :=
    d.toCoefficients.alpha_hyperplaneInput_apply y f.u₀ j
  rw [Coefficients.physicalContraction_apply,vecMulVec_mulVec,op_smul_eq_smul,
    mulVec_smul,Pi.mul_apply,smul_mulVec,hr,smul_smul]

theorem weight_mem (w : Word K) (hw : w ∈ f.S₂) : w * f.x ∈ nextCode d η := by
  have ht : w * f.x ∈ M d η * f.S := by
    rw [f.grows _ f.onS]
    exact ⟨w,hw,rfl⟩
  have hl : M d η * f.S ≤ nextCode d η :=
    Submodule.mul_le.mpr (fun _ hm v hv => Submodule.mul_mem_mul hm ((f.exactA _).mp hv).1)
  exact hl ht

theorem moment_read (w : Word K) (hw : w ∈ f.S₂) (y : Col K) :
    readV d (w * f.x * f.r y) = vecMulVec y (f.row w) := by
  ext a b
  obtain ⟨k,hk⟩ := f.readScalar (Pi.single b 1) (w*f.x) (f.weight_mem w hw)
  have hc := hk η
  rw [f.basic_read,f.unit_r,mul_one] at hc
  have hrow : f.row w b = k := by
    change (f.v₀ ᵥ* readV d (w*f.x)) b = k
    have ht := congrArg (fun z => f.v₀ ⬝ᵥ z) hc
    simpa only [dotProduct_mulVec,dotProduct_single_one,dotProduct_smul,f.hv,
      smul_eq_mul,mul_one] using ht
  have ht := hk y
  rw [f.basic_read,Matrix.mulVec_single_one] at ht
  rw [vecMulVec_apply,hrow,mul_comm (y a) k]
  exact congrFun ht a

end Frame
end R21.W
