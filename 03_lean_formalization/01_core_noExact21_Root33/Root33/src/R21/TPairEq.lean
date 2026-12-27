import R21.TBlocks
import R21.TObserve
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

def PairEq (d : Alg21 K) (η : ProfileCol K) (J : (Mat K)ˣ)
    (a y h f : ProfileCol K) (ζ : Fin 21 → K) : Prop :=
  η ⬝ᵥ h = 0 ∧ η ⬝ᵥ f = 0 ∧ LinearIndependent K ![h,f] ∧
  ∀ i u, h ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ u)) + (y ⬝ᵥ u) * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a))) =
    (u ⬝ᵥ (d.U i *ᵥ η)) * ζ i

theorem pair_equations (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (ht : profile d η = (2,4,1)) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0) (hj : J.val ∈ pencil d η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil d η) :
    ∃ h f : ProfileCol K, ∃ z : second d η, z ≠ 0 ∧ PairEq d η J a y h f z.val := by
  have hsec : finrank K (second d η) = 1 :=
    congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) ht
  obtain ⟨z,hz,hz'⟩ := pencil_lift d η hsec
  let x := J.val *ᵥ a
  have hx : x ≠ 0 := fun h => ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit)
    (h.trans (mulVec_zero _).symm))
  have h0 : bundle d η z η = 0 := by
    ext i j
    exact d.hyperplaneSecondConductorFamily_mem η z (Pi.single j 1) (Pi.single i 1)
  obtain ⟨h,f,hh,hf,hli,hfac⟩ := split_blocks (bundle d η z) η hn h0 _ _
    (independent_rank_one J x y hx hy) (hz' hj) (hz' hr)
  refine ⟨h,f,z,hz,hh,hf,hli,?_⟩
  intro i u
  have he : readB d η z u = vecMulVec (J.val *ᵥ u) h + (y ⬝ᵥ u) • vecMulVec x f := by
    have eq (t : ProfileCol K) : readB d η z u *ᵥ t =
        (vecMulVec (J.val *ᵥ u) h + (y ⬝ᵥ u) • vecMulVec x f) *ᵥ t := by
      rw [readB_apply,hfac]
      simp only [add_mulVec,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul]
      rw [smul_comm (f ⬝ᵥ t) (y ⬝ᵥ u)]
    ext i j
    simpa using congrFun (eq (Pi.single j 1)) i
  have hb := congrFun (d.beta_secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η u)) i
  change trace (d.V i * readB d η z u) =
    d.toCoefficients.alpha (hyperplaneInput η u).val i * z.val i at hb
  rw [he,Coefficients.alpha_hyperplaneInput_apply,Matrix.mul_add,Matrix.mul_smul,
    trace_add,trace_smul,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ h,dotProduct_comm _ f,smul_eq_mul] at hb
  exact hb

theorem axis_orthogonal (d : Alg21 K) (η : ProfileCol K)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (h : AxisForm d η J a y)
    (b : ProfileCol K) (hb : y ⬝ᵥ b = 0) :
    vecMulVec (J.val *ᵥ b) a ∈ traceComplement (envelope d η) ∧
      vecMulVec (J.val *ᵥ a) b ∈ traceComplement (envelope d η) := by
  constructor
  · apply (mem_traceComplement _ _).mpr
    intro C hC
    obtain ⟨hs,hr⟩ := h C hC
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hr
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,mulVec_mulVec,dotProduct_comm,
      Matrix.dotProduct_mulVec,← mulVec_transpose,hs,← hk,smul_dotProduct,hb,smul_zero]
  · apply (mem_traceComplement _ _).mpr
    intro C hC
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (h C hC).2
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,mulVec_mulVec,← hk,smul_dotProduct,hb,smul_zero]

#print axioms pair_equations
#print axioms axis_orthogonal
end R21.Joint
