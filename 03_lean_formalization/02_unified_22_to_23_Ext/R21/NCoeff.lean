import R21.NAxisWord
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

theorem trace_expansion (d : Alg21 K) (η : ProfileCol K) (C : Mat K) :
    separableMap matrixTracePairing η C =
      ∑ i, d.toCoefficients.gamma C i • d.toCoefficients.physicalContraction η i := by
  ext N q
  have h := congrArg (fun X : Mat K => trace (X * C))
    (d.physicalContraction_reconstruction η N (Pi.single q 1))
  simpa [separableMap_apply, Coefficients.gamma, traceCoordinates,
    Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, mul_comm] using h.symm

theorem coeff_in_gamma (hn : η ≠ 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (z : Fin 21 → K)
    (hz : ∀ T, (∑ i, z i • d.toCoefficients.physicalContraction η i T) ∈ K ∙ η) :
    z ∈ d.toCoefficients.gamma.range := by
  obtain ⟨l,hl⟩ := exists_dotProduct_eq_one η hn
  let F := ∑ i, z i • d.toCoefficients.physicalContraction η i
  let L := (dotProductBilin K K l).comp F
  let B : Mat K →ₗ[K] Module.Dual K (Mat K) := matrixTracePairing
  have he : finrank K (Mat K) = finrank K (Module.Dual K (Mat K)) := by
    unfold Module.Dual
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one]
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp matrixTracePairing_injective
  obtain ⟨C,hC⟩ := hs L
  have hf : F = separableMap matrixTracePairing η C := by
    apply LinearMap.ext
    intro T
    change F T = B C T • η
    rw [hC]
    change F T = (l ⬝ᵥ F T) • η
    have hm : F T ∈ K ∙ η := by
      simp only [F,LinearMap.sum_apply,LinearMap.smul_apply]
      exact hz T
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
    rw [← hr,dotProduct_smul,hl,smul_eq_mul,mul_one]
  rw [trace_expansion d] at hf
  refine ⟨C,?_⟩
  have h0 : ∑ i, (z i - d.toCoefficients.gamma C i) •
      d.toCoefficients.physicalContraction η i = 0 := by
    have sub (i : Fin 21) : (z i - d.toCoefficients.gamma C i) • d.toCoefficients.physicalContraction η i =
        z i • d.toCoefficients.physicalContraction η i - d.toCoefficients.gamma C i • d.toCoefficients.physicalContraction η i := by
      apply LinearMap.ext
      intro T
      funext j
      simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sub_mul]
    rw [Finset.sum_congr rfl (fun i _ => sub i),Finset.sum_sub_distrib,sub_eq_zero]
    exact hf
  exact funext fun i => (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 i)).symm

#print axioms trace_expansion
#print axioms coeff_in_gamma
end R21.Terminal
