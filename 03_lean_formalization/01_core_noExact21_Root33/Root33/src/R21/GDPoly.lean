import R21.BA
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option maxHeartbeats 520000
open Matrix Module MvPolynomial
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K]
abbrev V3 (K : Type*) := Fin 3 → K
abbrev Lin (K : Type*) [Field K] := Module.Dual K (V3 K)

def Thick (P : V3 K → Prop) : Prop :=
  ∀ p : MvPolynomial (Fin 3) K, p ≠ 0 → ∃ t, eval t p ≠ 0 ∧ P t

def Regular (f : V3 K → K) : Prop :=
  ∃ p : MvPolynomial (Fin 3) K, ∀ t, eval t p = f t

namespace Regular
variable {f g : V3 K → K}
theorem const (k : K) : Regular (fun _ : V3 K => k) := ⟨C k,fun _ => by simp⟩
theorem lin (l : Lin K) : Regular l := by
  refine ⟨∑ i, X i * C (l (Pi.single i 1)),?_⟩
  intro v
  have hv : (∑ i, v i • (Pi.single i 1 : V3 K)) = v := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using congrArg l hv

theorem coord (i : Fin 3) : Regular (fun v : V3 K => v i) := ⟨X i,fun _ => by simp⟩
theorem add (hf : Regular f) (hg : Regular g) : Regular (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun _ => by rw [map_add,hp,hq]⟩
theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun _ => by rw [map_sub,hp,hq]⟩
theorem mul (hf : Regular f) (hg : Regular g) : Regular (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun _ => by rw [map_mul,hp,hq]⟩
theorem sum {I : Type*} (s : Finset I) (F : I → V3 K → K)
    (h : ∀ i ∈ s, Regular (F i)) : Regular (fun t => ∑ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (0:K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
theorem prod {I : Type*} (s : Finset I) (F : I → V3 K → K)
    (h : ∀ i ∈ s, Regular (F i)) : Regular (fun t => ∏ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (1:K)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))
theorem everywhere (hf : Regular f) {P : V3 K → Prop} (h : Thick P)
    (hz : ∀ t, P t → f t = 0) (t : V3 K) : f t = 0 := by
  obtain ⟨p,hp⟩ := hf
  by_cases he : p = 0
  · rw [← hp,he,map_zero]
  obtain ⟨z,hz',ht⟩ := h p he
  exact False.elim (hz' ((hp z).trans (hz z ht)))

theorem cut (hf : Regular f) (hn : ∃ t, f t ≠ 0) {P : V3 K → Prop} (h : Thick P) :
    Thick (fun t => P t ∧ f t ≠ 0) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨v,hv⟩ := hn
  have h0 : p ≠ 0 := by intro hz;exact hv (by rw [← hp,hz,map_zero])
  intro q hq
  obtain ⟨t,ht,he⟩ := h (q*p) (mul_ne_zero hq h0)
  rw [map_mul,hp] at ht
  exact ⟨t,left_ne_zero_of_mul ht,he,right_ne_zero_of_mul ht⟩
end Regular
end R21.GD
