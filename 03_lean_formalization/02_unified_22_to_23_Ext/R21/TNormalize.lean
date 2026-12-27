import R21.TBalance
set_option autoImplicit false
set_option maxHeartbeats 680000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Joint R21.Route
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K]

theorem pair_raw (d : Alg21 K) (t : ProfileCol K) (u : Fin 21 → Kˣ)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (z : Fin 21 → K)
    (he : PairEq (d.rescale u) t J a y h f z) :
    PairEq d t J a y h f (fun i => (↑((u i)⁻¹) : K) * z i) := by
  refine ⟨he.1,he.2.1,he.2.2.1,fun i v => ?_⟩
  have hh := he.2.2.2 i v
  simp only [rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,dotProduct_smul,
    smul_eq_mul] at hh
  rw [hh]
  ring

theorem normalize (d : Alg21 K) (t l r g e u : ProfileCol K)
    (A B : K) (H : ProfileCol K) (J : (Mat K)ˣ)
    (a y h f : ProfileCol K) (z : Fin 21 → K)
    (he : PairEq d t J a y h f z)
    (h1 : y ⬝ᵥ (A • l - B • r) = 0)
    (h2 : g ⬝ᵥ (J.val *ᵥ a) = 0)
    (h3 : J.val *ᵥ (A • l - B • r) = (A * (g ⬝ᵥ (J.val *ᵥ l))) • e)
    (h4 : A * (g ⬝ᵥ (J.val *ᵥ l)) ≠ 0) (h5 : ∃ k : K, H = k • h) :
    ∃ (w : Fin 21 → K) (R : Mat K),
      R *ᵥ t = 0 ∧
      (∀ i, d.toCoefficients.beta R i = w i * (l ⬝ᵥ (d.U i *ᵥ t))) ∧
      A * (g ⬝ᵥ (R *ᵥ u)) = H ⬝ᵥ u ∧
      ∀ i, w i * ((A • l - B • r) ⬝ᵥ (d.U i *ᵥ t)) = H ⬝ᵥ (d.V i *ᵥ e) := by
  obtain ⟨k,hk⟩ := h5
  let s := k / (A * (g ⬝ᵥ (J.val *ᵥ l)))
  have hs : s * (A * (g ⬝ᵥ (J.val *ᵥ l))) = k := div_mul_cancel₀ _ h4
  let T := vecMulVec (J.val *ᵥ l) h + (y ⬝ᵥ l) • vecMulVec (J.val *ᵥ a) f
  refine ⟨fun i => s * z i,s • T,?_,?_,?_,?_⟩
  · unfold T
    simp only [smul_mulVec,add_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      show h ⬝ᵥ t = 0 from (dotProduct_comm _ _).trans he.1,
      show f ⬝ᵥ t = 0 from (dotProduct_comm _ _).trans he.2.1,
      zero_smul,smul_zero,zero_add]
  · intro i
    change trace (d.V i * (s • T)) = _
    unfold T
    rw [Matrix.mul_smul,trace_smul,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,
      mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,dotProduct_comm _ h,
      dotProduct_comm _ f,smul_eq_mul,smul_eq_mul,he.2.2.2]
    ring
  · unfold T
    rw [smul_mulVec,add_mulVec,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,dotProduct_smul,dotProduct_add,dotProduct_smul,
      dotProduct_smul,dotProduct_smul,h2,hk,smul_dotProduct]
    simp only [smul_eq_mul]
    linear_combination (h ⬝ᵥ u) * hs
  · intro i
    have hh := he.2.2.2 i (A • l - B • r)
    rw [h1,zero_mul,add_zero,h3,mulVec_smul,dotProduct_smul,smul_eq_mul] at hh
    rw [hk,smul_dotProduct,smul_eq_mul]
    linear_combination (h ⬝ᵥ (d.V i *ᵥ e)) * hs - s * hh

#print axioms pair_raw
#print axioms normalize
end R21.Pole
