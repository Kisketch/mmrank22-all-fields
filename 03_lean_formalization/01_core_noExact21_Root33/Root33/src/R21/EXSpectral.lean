import R21.EXFourRead
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {d : Full K}

theorem too_many [IsAlgClosed K] (hd : finrank K S = 4)
    (A : Box K →ₗ[K] Box K) (hs : ∀ T ∈ S, ¬ IsUnit (A T))
    (l : Fin 21 → Module.Dual K S) (hl : ∀ T : S, (∀ i, l i T = 0) → T = 0)
    (c : Fin 21 → K) (he : ∀ i, ∀ T : S, sand d i T.val = c i • A T.val + l i T • (1 : Box K)) :
    False := by
  obtain ⟨J,inst,j,hj,hne,hall⟩ := select_four hd l hl
  letI : Fintype J := inst
  have hc (a) : c (j a) ≠ 0 := by
    intro hz
    exact no_scalar_on_four (d := d) hd (j a) _ (hne a) (fun T => by rw [he,hz,zero_smul,zero_add])
  obtain ⟨u,v,hpair⟩ := five_values (K := K) (J := Option J)
    (by rw [Fintype.card_option,hj])
  obtain ⟨U,hU⟩ := hall (fun a => c (j a) * (u (some a) - u none))
  obtain ⟨V,hV⟩ := hall (fun a => c (j a) * (v (some a) - v none))
  obtain ⟨x,y,hxy,hT⟩ := choose_singular U.val V.val
  let T : S := x • U + y • V
  let w := fun a => x * u a + y * v a
  let B := w none • (1 : Box K) - A T.val
  have hspec (a : Option J) : ¬ IsUnit (w a • (1 : Box K) - B) := by
    cases a with
    | none =>
      unfold B
      rw [sub_sub_cancel]
      exact hs T.val T.property
    | some a =>
      let i := j a
      have ht : l i T = c i * (w (some a) - w none) := by
        unfold T i w
        rw [map_add,map_smul,map_smul,hU,hV,smul_eq_mul,smul_eq_mul]
        ring
      have heq : sand d i T.val = c i • (w (some a) • (1 : Box K) - B) := by
        rw [he,ht,← smul_smul]
        unfold B
        rw [sub_smul,smul_sub,smul_sub,smul_sub]
        abel
      intro h
      have hb : IsUnit (sand d i T.val) := by
        rw [heq,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,isUnit_iff_ne_zero]
        exact mul_ne_zero (pow_ne_zero _ (hc a)) (isUnit_iff_ne_zero.mp
          ((Matrix.isUnit_iff_isUnit_det _).mp h))
      change IsUnit (d.V i * T.val * d.U i) at hb
      rw [Matrix.isUnit_iff_isUnit_det,det_mul,det_mul,isUnit_iff_ne_zero] at hb
      exact hT ((Matrix.isUnit_iff_isUnit_det T.val).mpr (isUnit_iff_ne_zero.mpr
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hb).1).2))
  have hh := (hpair x y hxy).trans (spectral_bound B w hspec)
  omega

end R21.W
