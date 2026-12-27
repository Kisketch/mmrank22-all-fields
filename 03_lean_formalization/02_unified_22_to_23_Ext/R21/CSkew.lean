import R21.COffset

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

def skewTop (A : Mat K) : Prop :=
  A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 0 1 = -A 1 0

def SkewCut (H : Mat K) (T : Submodule K (Mat K)) : Prop :=
  ∀ A, skewTop A → trace (H * A) = 0 → A ∈ T

def killEntry (H A : Mat K) (r c : Fin 3) : Mat K :=
  A - (trace (H * A) * (H c r)⁻¹) • Matrix.single r c 1

theorem kill_zero (H A : Mat K) (r c : Fin 3) (hn : H c r ≠ 0) :
    trace (H * killEntry H A r c) = 0 := by
  rw [killEntry, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, trace_mul_single,
    MulOpposite.op_one, one_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hn,mul_one,sub_self]

theorem kill_skew (H A : Mat K) (r : Fin 3) (ha : skewTop A) :
    skewTop (killEntry H A r 2) := by
  simpa [skewTop,killEntry,Matrix.single_apply] using ha

theorem SliceCover.skew_bottom (h : SliceCover U V W T J) (hc : J.card = 13)
    (H : Mat K) (ht : SkewCut H T) (hn : H 2 2 ≠ 0) : False := by
  let X := fun k => killEntry H (axesA K k) 2 2
  have hx : OffsetA X := by
    intro k i j hij
    rcases hij with hi|hj
    · simp [X,killEntry,Matrix.single_apply,hi,Ne.symm hi]
    · simp [X,killEntry,Matrix.single_apply,hj,Ne.symm hj]
  apply h.offset_forbidden hc X hx
  intro k
  apply ht _ _ (kill_zero H _ 2 2 hn)
  apply kill_skew
  fin_cases k <;> simp [skewTop,axesA,Matrix.single_apply]

theorem SliceCover.skew_cross (h : SliceCover U V W T J) (hc : J.card = 13)
    (H : Mat K) (ht : SkewCut H T) (hz : H 2 2 = 0)
    (hn : H 2 0 ≠ 0) (he : H 2 0 = H 0 2) : False := by
  let X := fun k => killEntry H (axesB K k) 0 2
  have hx : ThickB X := by
    intro k i j hij
    rcases hij with rfl|rfl|hi|hj
    · simp [X,killEntry,axesB,Matrix.mul_sub,trace_sub,trace_mul_single,he]
    · simp [X,killEntry,axesB,trace_mul_single,hz]
    · simp [X,killEntry,Matrix.single_apply,hi,Ne.symm hi]
    · simp [X,killEntry,Matrix.single_apply,hj,Ne.symm hj]
  apply h.thickB_forbidden hc X hx
  intro k
  apply ht _ _ (kill_zero H _ 0 2 hn)
  apply kill_skew
  fin_cases k <;> simp [skewTop,axesB,Matrix.single_apply]

end R21
