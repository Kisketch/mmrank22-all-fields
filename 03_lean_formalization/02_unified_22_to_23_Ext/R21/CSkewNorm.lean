import R21.CSkew
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem choose_pair (r s u v : K) (hr : r ≠ 0 ∨ s ≠ 0) (hu : u ≠ 0 ∨ v ≠ 0) :
    ∃ a b c d : K, a*d - c*b ≠ 0 ∧ r*a + s*b ≠ 0 ∧ a*u + b*v ≠ 0 := by
  by_cases ha : r ≠ 0 ∧ u ≠ 0
  · exact ⟨1,0,0,1,by simp [ha.1,ha.2]⟩
  by_cases hb : s ≠ 0 ∧ v ≠ 0
  · exact ⟨0,1,1,0,by simp [hb.1,hb.2]⟩
  refine ⟨1,1,0,1,?_⟩
  by_cases h : r = 0
  · have hs := hr.resolve_left (not_not.mpr h)
    have hv := not_not.mp (fun hn => hb ⟨hs,hn⟩)
    have h0 := hu.resolve_right (not_not.mpr hv)
    simp [h,hs,hv,h0]
  · have h0 := not_not.mp (fun hn => ha ⟨h,hn⟩)
    have hv := hu.resolve_left (not_not.mpr h0)
    have hs := not_not.mp (fun hn => hb ⟨hn,hv⟩)
    simp [h,h0,hv,hs]

theorem skew_normal (H : Mat K) (hz : H 2 2 = 0) (hr : H 2 0 ≠ 0 ∨ H 2 1 ≠ 0)
    (hu : H 0 2 ≠ 0 ∨ H 1 2 ≠ 0) :
    ∃ P Q : (Mat K)ˣ, (∀ A : Mat K, skewTop A → skewTop ((P : Mat K) * A * (Q : Mat K))) ∧
      ((Q : Mat K) * H * (P : Mat K)) 2 2 = 0 ∧ ((Q : Mat K) * H * (P : Mat K)) 2 0 ≠ 0 ∧
      ((Q : Mat K) * H * (P : Mat K)) 2 0 = ((Q : Mat K) * H * (P : Mat K)) 0 2 := by
  obtain ⟨a,b,c,d,hdet,h1,h2⟩ := choose_pair _ _ _ _ hr hu
  let z := (a * H 0 2 + b * H 1 2) * (H 2 0 * a + H 2 1 * b)⁻¹
  have hn : z ≠ 0 := mul_ne_zero h2 (inv_ne_zero h1)
  let L : Mat K := !![a,c,0; b,d,0; 0,0,1]
  let R : Mat K := !![a,b,0; c,d,0; 0,0,z]
  have hL : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [L,Matrix.det_fin_three] using hdet
  have hR : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hval : R.det = (a*d-c*b)*z := by simp [R,Matrix.det_fin_three]; ring
    rw [hval]
    exact mul_ne_zero hdet hn
  refine ⟨hL.unit,hR.unit,?_,?_,?_,?_⟩
  · intro A ha
    change skewTop (L * A * R)
    obtain ⟨e0,e1,ea⟩ := ha
    refine ⟨?_,?_,?_⟩ <;> simp [L,R,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ,e0,e1,ea] <;> ring
  · change (R * H * L) 2 2 = 0
    simp [L,R,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ,hz]
  · change (R * H * L) 2 0 ≠ 0
    have he : (R * H * L) 2 0 = z * (H 2 0 * a + H 2 1 * b) := by
      simp [L,R,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ]; ring
    rw [he]
    exact mul_ne_zero hn h1
  · change (R * H * L) 2 0 = (R * H * L) 0 2
    have he : z * (H 2 0 * a + H 2 1 * b) = a * H 0 2 + b * H 1 2 := by
      unfold z
      rw [mul_assoc,inv_mul_cancel₀ h1,mul_one]
    simp [L,R,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_succ]
    linear_combination he

theorem SliceCover.skew_forbidden (h : SliceCover U V W T J) (hc : J.card = 13)
    (H : Mat K) (ht : SkewCut H T)
    (hr : H 2 0 ≠ 0 ∨ H 2 1 ≠ 0 ∨ H 2 2 ≠ 0)
    (hu : H 0 2 ≠ 0 ∨ H 1 2 ≠ 0 ∨ H 2 2 ≠ 0) : False := by
  by_cases hz : H 2 2 = 0
  · obtain ⟨P,Q,hs,h0,hn,he⟩ := skew_normal H hz (by simpa [hz] using hr) (by simpa [hz] using hu)
    apply (h.pull P Q).skew_cross hc _ _ h0 hn he
    intro A ha hA
    apply ht _ (hs A ha)
    rw [← Matrix.mul_assoc H,trace_mul_comm _ (Q : Mat K)]
    simpa only [Matrix.mul_assoc] using hA
  · exact h.skew_bottom hc H ht hz

end R21
