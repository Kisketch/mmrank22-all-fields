import R21.EXTransfer
import R21.EXSpectral
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Defect
variable (p : Defect d η)
include p

theorem use_sand [IsAlgClosed K] (h : ∀ x, Tied d (L d η) x) (j : Fin 21)
    (hu : ¬ IsUnit (d.U j)) (Z : Box K) (hz : Z ∈ L d η)
    (hn : sand d j Z ≠ 0) : False := by
  let A := sand d j
  have hi : Detect (L d η) A := sand_inj h p.five.dimL j hu Z hz hn
  obtain ⟨q,hq,hj⟩ := p.kernel j hu
  have hq0 : q ≠ 0 := fun e => hq (by rw [e];exact Submodule.zero_mem _)
  obtain ⟨z,hz0⟩ := exists_dotProduct_eq_one q hq0
  have ha (T : Box K) (_ : T ∈ L d η) : A T *ᵥ q = 0 := by
    unfold A
    rw [sandwich,Coefficients.physicalContraction_apply,hj,mulVec_zero,mulVec_zero]
  have hs (T : Box K) (ht : T ∈ L d η) : ¬ IsUnit (A T) := fun hu =>
    hq0 (Matrix.mulVec_injective_iff_isUnit.mpr hu ((ha T ht).trans (mulVec_zero _).symm))
  let l (i : Fin 21) : Module.Dual K (L d η) :=
    (dotProductBilin K K z).comp (((Matrix.mulVecBilin K K).flip q).comp
      ((sand d i).domRestrict (L d η)))
  have hc (i : Fin 21) : Coupled (L d η) A (sand d i) := by
    intro t T hT U hU a b
    unfold A
    simp only [sandwich]
    exact h t j i T hT U hU a b
  have hex (i) : ∃ c : K, ∀ T : L d η,
      sand d i T.val = c • A T.val + l i T • (1 : Box K) := by
    let m (T : Box K) := z ⬝ᵥ (sand d i T *ᵥ q)
    have hm (T) (ht : T ∈ L d η) : sand d i T *ᵥ q = m T • q := by
      obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp
        ((hc i).preserve p.five.dimL hi hq0 ha T ht)
      change k • q = sand d i T *ᵥ q at hk
      unfold m
      rw [← hk,dotProduct_smul,hz0,smul_eq_mul,mul_one]
    obtain ⟨c,he⟩ := (hc i).transfer p.five.dimL hi hq0 ha m hm
    exact ⟨c,fun T => he _ T.property⟩
  choose c he using hex
  refine too_many p.five.dimL A hs l ?_ c he
  intro T hT
  have ht := d.physicalContraction_reconstruction q T.val z
  have hzero (i : Fin 21) : z ⬝ᵥ d.toCoefficients.physicalContraction q i T.val = 0 := by
    rw [← sandwich]
    exact hT i
  simp only [hzero,zero_smul,Finset.sum_const_zero,hz0,one_smul] at ht
  exact Subtype.ext ht.symm

theorem units [IsAlgClosed K] (hg : General d η) (j : Fin 21) (hj : j ∈ p.highSet) :
    IsUnit (d.U j) := by
  by_contra hu
  have h := p.fixed_all hg j hj hu
  have hv : Vanish d η := by
    intro i hi T ht y
    rw [← sandwich]
    have hz : sand d i T = 0 := by
      by_contra hn
      exact p.use_sand h i (p.all_singular j hj hu i hi) T ht hn
    rw [hz,zero_mulVec]
  have hn := p.five.fifteen hv
  have hl := p.act_large
  omega
end Defect
end R21.W
