import R21.HGerm
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option autoImplicit false
set_option maxHeartbeats 730000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K]

namespace Germ
variable {P : ProfileCol K → Prop} {p : ProfileCol K}
  {f g : ProfileCol K → K} {a b : K}

theorem sum_zero {I : Type*} (S : Finset I) (u : I → ProfileCol K → K)
    (h : ∀ i ∈ S, Germ P p (u i) 0) :
    Germ P p (fun t => ∑ i ∈ S, u i t) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using (const (P := P) (p := p) 0)
  | @insert i S hi ih =>
    have hh := (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))
    rw [zero_add] at hh
    exact hh.congr (fun t _ => by rw [Finset.sum_insert hi])

theorem derivative (L : Form K) (i : Fin 3) :
    pderiv i (poly L) = C (L (Pi.single i 1)) := by
  rw [poly,map_sum,Finset.sum_eq_single i]
  · simp [pderiv_mul]
  · intro j _ hji
    rw [pderiv_mul,pderiv_X_of_ne hji,pderiv_C,mul_zero,zero_mul,zero_add]
  simp

theorem no_linear_product (hd : R21.Joint.Dense P) (hf : Germ P p f 0) (hg : Germ P p g 0)
    (L : Form K) (he : ∀ t, P t → f t * g t = L t) : L = 0 := by
  have h0 : L p = 0 := by
    have hh := ((hf.mul hg).congr (g := fun t => L t) he).value hd (GD.Regular.lin L)
    rwa [zero_mul] at hh
  obtain ⟨D,N,hD,hN,hf⟩ := hf
  obtain ⟨E,M,hE,hM,hg⟩ := hg
  rw [mul_zero] at hN hM
  have h : (D*E)*poly L - N*M = 0 := by
    apply dense_poly hd
    intro t ht
    rw [map_sub,map_mul,map_mul,map_mul,poly_eval,← hf t ht,← hg t ht,← he t ht]
    ring
  have h' (i : Fin 3) : L (Pi.single i 1) = 0 := by
    have hh := congrArg (fun X : MvPolynomial (Fin 3) K => eval p (pderiv i X)) (sub_eq_zero.mp h)
    rw [pderiv_mul,pderiv_mul (f := N),derivative] at hh
    simp only [map_add,map_mul,hN,hM,poly_eval,h0,eval_C,mul_zero,zero_mul,add_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hD hE)
  apply LinearMap.ext
  intro t
  have hz : eval t (poly L) = 0 := by simp [poly,h']
  rw [poly_eval] at hz
  exact hz

#print axioms sum_zero
#print axioms derivative
#print axioms no_linear_product
end Germ
end R21.Solo
