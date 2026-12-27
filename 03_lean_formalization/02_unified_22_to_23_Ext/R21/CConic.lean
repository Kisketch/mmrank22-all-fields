import R21.CSkewNorm

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem FullSides.dual (h : FullSides T) : FullSides (transposeSpace T) := by
  constructor
  · intro B hb
    have he := h.2 Bᵀ (by
      intro X hx
      have hx' : Xᵀ ∈ transposeSpace T := by change (Xᵀ)ᵀ ∈ T; rwa [Matrix.transpose_transpose]
      simpa using congrArg Matrix.transpose (hb Xᵀ hx'))
    simpa using he
  · intro B hb
    have he := h.1 Bᵀ (by
      intro X hx
      have hx' : Xᵀ ∈ transposeSpace T := by change (Xᵀ)ᵀ ∈ T; rwa [Matrix.transpose_transpose]
      simpa using congrArg Matrix.transpose (hb Xᵀ hx'))
    simpa using he

theorem FullSides.pull (h : FullSides T) (P Q : (Mat K)ˣ) :
    FullSides (pullSpace T P Q) := by
  have hm (X : Mat K) (hx : X ∈ T) :
      (↑P⁻¹ : Mat K) * X * (↑Q⁻¹ : Mat K) ∈ pullSpace T P Q := by
    change (P : Mat K) * ((↑P⁻¹ : Mat K) * X * (↑Q⁻¹ : Mat K)) * (Q : Mat K) ∈ T
    rw [← Matrix.mul_assoc (P : Mat K),← Matrix.mul_assoc (P : Mat K),Units.mul_inv,
      one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
    exact hx
  constructor
  · intro B hb
    have he := h.1 (B * (↑P⁻¹ : Mat K)) (by
      intro X hx
      have hh := congrArg (fun M : Mat K => M * (Q : Mat K)) (hb _ (hm X hx))
      simpa only [Matrix.mul_assoc, Units.inv_mul,mul_one,zero_mul] using hh)
    have hh := congrArg (fun M : Mat K => M * (P : Mat K)) he
    simpa only [Matrix.mul_assoc,Units.inv_mul,mul_one,zero_mul] using hh
  · intro B hb
    have he := h.2 ((↑Q⁻¹ : Mat K) * B) (by
      intro X hx
      have hh := congrArg (fun M : Mat K => (P : Mat K) * M) (hb _ (hm X hx))
      simpa only [← Matrix.mul_assoc, Units.mul_inv,one_mul,mul_zero] using hh)
    have hh := congrArg (fun M : Mat K => (Q : Mat K) * M) he
    simpa only [← Matrix.mul_assoc,Units.mul_inv,one_mul,mul_zero] using hh

theorem SliceCover.no_skew (h : SliceCover U V W T J) (hc : J.card = 13)
    (hs : FullSides T) (H : Mat K) (ht : SkewCut H T) : False := by
  let e : Fin 3 → K := Pi.single 2 1
  have he : e ≠ 0 := by simp [e]
  apply h.skew_forbidden hc H ht
  · by_contra! hz
    have heq (v : Fin 3 → K) : vecMulVec e v ∈ transposeSpace T := by
      change (vecMulVec e v)ᵀ ∈ T
      rw [Matrix.transpose_vecMulVec]
      apply ht
      · simp [skewTop,vecMulVec,e,Pi.single_apply]
      · rw [Matrix.mul_vecMulVec, trace_vecMulVec]
        simp [e,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.single_apply,hz.1,hz.2.1,hz.2.2]
    have := h.dual.whole_row hs.dual e he heq
    omega
  · by_contra! hz
    have heq (v : Fin 3 → K) : vecMulVec e v ∈ T := by
      apply ht
      · simp [skewTop,vecMulVec,e,Pi.single_apply]
      · rw [Matrix.mul_vecMulVec,trace_vecMulVec]
        have hh : H *ᵥ e = 0 := by
          funext i
          fin_cases i <;> simp [e, hz.1,hz.2.1,hz.2.2]
        simp [hh]
    have := h.whole_row hs e he heq
    omega

end R21
