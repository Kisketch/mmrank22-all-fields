import R21.WEqual
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem Five.no_same (h : Five d η) (k : Word K) (hk : k ∈ Rel d η)
    (i : Fin 21) (hi : k i ≠ 0) (hu : ∀ j, k j ≠ 0 → d.U j = d.U i) : False := by
  obtain ⟨u,he⟩ := read_exists h.good.1 h.one
  have hn (j : Fin 21) : u ⬝ᵥ (d.U j *ᵥ η) = 1 := by
    have hm := congrFun he j
    change d.toCoefficients.alpha (hyperplaneInput η u).val j = 1 at hm
    rwa [Coefficients.alpha_hyperplaneInput_apply] at hm
  have hv : ∑ j, k j • d.V j = 0 := by
    ext a b
    have ht := congrFun (DFunLike.congr_fun (LinearMap.mem_ker.mp hk)
      (vecMulVec (Pi.single b 1) u)) a
    simpa only [Fintype.linearCombination_apply, LinearMap.sum_apply,LinearMap.smul_apply,
      Finset.sum_apply,Pi.smul_apply,LinearMap.zero_apply,Pi.zero_apply,
      Coefficients.physicalContraction_apply,vecMulVec_mulVec,hn,op_smul_eq_smul,
      one_smul,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.sum_apply,
      Matrix.smul_apply,Matrix.zero_apply] using ht
  let r := (k i)⁻¹ • d.W i
  let d' : Full K := {
    U := d.U
    V := d.V
    W := fun j => d.W j - k j • r
    exact_formula := by
      intro A B
      have hz : ∑ j, k j * trace (d.V j * B) = 0 := by
        have ht := congrArg (fun X => trace (X * B)) hv
        simpa only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,
          Matrix.zero_mul,trace_zero] using ht
      rw [d.exact_formula]
      simp only [Coefficients.evaluate,smul_sub,Finset.sum_sub_distrib]
      symm
      apply sub_eq_self.mpr
      calc
        _ = ∑ j, (trace (d.U i * A) * (k j * trace (d.V j * B))) • r := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : k j = 0
          · simp [hj]
          rw [hu j hj,smul_smul]
          congr 1
          ring
        _ = 0 := by rw [← Finset.sum_smul,← Finset.mul_sum,hz,mul_zero,zero_smul] }
  have nz := (d'.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl i).2.2
  exact nz (show d.W i - k i • r = 0 by unfold r;rw [smul_smul,mul_inv_cancel₀ hi,one_smul,sub_self])

theorem Five.no_high (h : Five d η) (hg : MatrixDirectionGeneric d.U η)
    (hr : Regular (M d η) (D d η)) (i : Fin 21) (ha : Active (D d η) i) :
    ¬ High d η i := by
  intro hi
  obtain ⟨k,hk,hki,hkj⟩ := h.concentrated hr hi ha
  exact h.no_same k hk i hki (fun j hj => h.equal_high hg i j hi (hkj j hj))

theorem Five.pure (h : Five d η) (hg : MatrixDirectionGeneric d.U η)
    (hr : Regular (M d η) (D d η)) (i : Fin 21) (ha : Active (D d η) i) :
    ∃ r : Col K, vecMulVec (d.U i *ᵥ η) r = d.U i := by
  obtain ⟨u,he⟩ := read_exists h.good.1 h.one
  have hn := congrFun he i
  change d.toCoefficients.alpha (hyperplaneInput η u).val i = 1 at hn
  rw [Coefficients.alpha_hyperplaneInput_apply] at hn
  have hr' := h.no_high hg hr i ha
  refine ⟨fun b => u ⬝ᵥ (d.U i *ᵥ Pi.single b 1),?_⟩
  ext a b
  let w := Pi.single a 1 - (d.U i *ᵥ η) a • u
  have hw : w ⬝ᵥ (d.U i *ᵥ η) = 0 := by
    simp [w,sub_dotProduct,smul_dotProduct,hn]
  have hz : w ⬝ᵥ (d.U i *ᵥ Pi.single b 1) = 0 := by
    by_contra hne
    apply hr'
    refine ⟨w,Pi.single b 1,?_,?_⟩
    · exact (d.toCoefficients.alpha_hyperplaneInput_apply η w i).trans hw
    · exact (d.toCoefficients.alpha_hyperplaneInput_apply _ w i).symm ▸ hne
  rw [show w = Pi.single a 1 - (d.U i *ᵥ η) a • u from rfl, sub_dotProduct,
    single_dotProduct,one_mul,smul_dotProduct,smul_eq_mul] at hz
  have hx := (sub_eq_zero.mp hz).symm
  rw [Matrix.mulVec_single_one] at hx
  simpa only [vecMulVec,Matrix.of_apply,Matrix.mulVec_single_one,Matrix.col_apply] using hx

end R21.W
