import R21.TDense
set_option autoImplicit false
set_option maxHeartbeats 520000
open Matrix Module MMRank R21.Joint R21.Route MvPolynomial
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K]

abbrev PoleVector (K : Type*) := Fin 3 → K
abbrev Form (K : Type*) [Field K] := Module.Dual K (PoleVector K)

noncomputable def poly (f : Form K) : MvPolynomial (Fin 3) K :=
  ∑ j, X j * C (f (Pi.single j 1))

@[simp] theorem poly_eval (f : Form K) (x : PoleVector K) : eval x (poly f) = f x := by
  simp only [poly,map_sum,map_mul,eval_X,eval_C]
  have he : ∑ j, x j • (Pi.single j 1 : PoleVector K) = x := by
    ext i;simp [Finset.sum_apply,Pi.single_apply]
  exact (show ∑ j, x j * f (Pi.single j 1) = f x by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f he)

def OnPlane (A : Form K) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ t : PoleVector K, A t = 0 ∧ eval t p ≠ 0

theorem plane_product [Infinite K] {A : Form K} {p q : MvPolynomial (Fin 3) K}
    (hp : OnPlane A p) (hq : OnPlane A q) : OnPlane A (p*q) := by
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨y,hy,hq⟩ := hq
  let f (i : Fin 3) : MvPolynomial (Fin 3) K := X 0 * C (x i) + X 1 * C (y i)
  have he (t : PoleVector K) (p : MvPolynomial (Fin 3) K) :
      eval t (aeval f p) = eval (t 0 • x + t 1 • y) p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => simp [f,hp]
  have h1 : aeval f p ≠ 0 := by
    intro h
    have hh := he ![1,0,0] p
    simp [h] at hh
    exact hp hh.symm
  have h2 : aeval f q ≠ 0 := by
    intro h
    have hh := he ![0,1,0] q
    simp [h] at hh
    exact hq hh.symm
  obtain ⟨t,ht⟩ : ∃ t, eval t (aeval f p * aeval f q) ≠ 0 := by
    by_contra! hz
    exact mul_ne_zero h1 h2 (MvPolynomial.funext (by simpa using hz))
  rw [map_mul,he,he] at ht
  exact ⟨t 0 • x + t 1 • y,by simp [hx,hy],by rwa [map_mul]⟩

theorem plane_prod [Infinite K] (A : Form K) {I : Type*}
    (s : Finset I) (P : I → MvPolynomial (Fin 3) K)
    (h : ∀ i, OnPlane A (P i)) : OnPlane A (∏ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,map_zero _,by simp⟩
  | @insert i s hi ih => rw [Finset.prod_insert hi];exact plane_product (h i) ih

theorem proportional (A B : Form K) (p : PoleVector K) (hp : A p ≠ 0)
    (h : ¬ OnPlane A (poly B)) :
    ∃ k : K, ∀ t, B t = k * A t := by
  refine ⟨B p / A p,fun t => ?_⟩
  have hz : B (t - (A t / A p) • p) = 0 := by
    by_contra h0
    exact h ⟨t - (A t / A p) • p,by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self],
      by rw [poly_eval];exact h0⟩
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz
  rw [hz]
  ring

#print axioms plane_product
#print axioms proportional
end R21.Pole

