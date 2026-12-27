import R21.TEnvelopeSplit
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem compare_read (hn : η ≠ 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (w : firstD d η) (l v n : ProfileCol K) (j : Fin 21)
    (hv : d.V j = vecMulVec v n)
    (he : sliceMap d η w l = vecMulVec (d.U j *ᵥ η) n) :
    ∀ i, w.val i * (l ⬝ᵥ (d.U i *ᵥ v)) = if i = j then 1 else 0 := by
  let Q := d.toCoefficients.physicalContraction η
  let F := fun (z : firstD d η) (u : ProfileCol K) (i : Fin 21) => z.val i * (u ⬝ᵥ (d.U i *ᵥ v))
  have hsum (z : firstD d η) (u : ProfileCol K) (T : Mat K) :
      ∑ i, F z u i • Q i T = trace (T * sliceMap d η z u) • v := by
    have h := d.physicalContraction_weighted_reconstruction η hn z u v T
    have ha (i) : d.toCoefficients.alpha (vecMulVec v u) i = u ⬝ᵥ (d.U i *ᵥ v) :=
      d.toCoefficients.alpha_hyperplaneInput_apply v u i
    simp_rw [ha] at h
    exact h
  let x := fun i => F w l i - (if i = j then (1:K) else 0)
  have h0 : ∑ i, x i • Q i = 0 := by
    apply LinearMap.ext
    intro T
    simp only [x,LinearMap.sum_apply,LinearMap.smul_apply,sub_smul,mul_smul,Finset.sum_sub_distrib,
      ← Finset.smul_sum,hsum,LinearMap.zero_apply]
    rw [Finset.sum_eq_single j (f := fun i => (if i = j then (1:K) else 0) • Q i T)]
    · rw [if_pos rfl,one_smul,he]
      change _ - d.V j *ᵥ (T *ᵥ (d.U j *ᵥ η)) = 0
      rw [hv,mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,
        dotProduct_comm n,sub_self]
    · intro i _ hij; simp [hij]
    · simp
  intro i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli x h0 i)

#print axioms compare_read
end R21.Pole
