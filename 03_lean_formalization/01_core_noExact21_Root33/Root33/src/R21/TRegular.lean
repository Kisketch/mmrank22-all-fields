import R21.TPoleFamily
set_option autoImplicit false
set_option maxHeartbeats 760000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route MvPolynomial
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K]

def RegularAt (P : PoleVector K → Prop) (A : Form K) (f : PoleVector K → K) : Prop :=
  ∃ D N : MvPolynomial (Fin 3) K, OnPlane A D ∧
    ∀ t, P t → eval t D * f t = eval t N

namespace RegularAt
variable {P : PoleVector K → Prop} {A : Form K} {f g : PoleVector K → K}

theorem congr (h : RegularAt P A f) (he : ∀ t, P t → f t = g t) : RegularAt P A g := by
  obtain ⟨D,N,hD,hh⟩ := h
  exact ⟨D,N,hD,fun t ht => by rw [← he t ht,hh t ht]⟩

theorem pol (N : MvPolynomial (Fin 3) K) : RegularAt P A (fun t => eval t N) :=
  ⟨1,N,⟨0,map_zero _,by simp⟩,fun t _ => by simp⟩

theorem const (a : K) : RegularAt P A (fun _ => a) :=
  (pol (C a)).congr (fun _ _ => eval_C a)

theorem lin (a : Form K) : RegularAt P A (fun t => a t) :=
  (pol (poly a)).congr (fun t _ => poly_eval a t)

variable [Infinite K]

theorem mul (hf : RegularAt P A f) (hg : RegularAt P A g) :
    RegularAt P A (fun t => f t * g t) := by
  obtain ⟨D,N,hD,hf⟩ := hf
  obtain ⟨E,M,hE,hg⟩ := hg
  refine ⟨D*E,N*M,plane_product hD hE,?_⟩
  intro t ht
  rw [map_mul,map_mul,← hf t ht,← hg t ht,mul_mul_mul_comm]

theorem add (hf : RegularAt P A f) (hg : RegularAt P A g) :
    RegularAt P A (fun t => f t + g t) := by
  obtain ⟨D,N,hD,hf⟩ := hf
  obtain ⟨E,M,hE,hg⟩ := hg
  refine ⟨D*E,N*E+M*D,plane_product hD hE,?_⟩
  intro t ht
  rw [map_mul,map_add,map_mul,map_mul,← hf t ht,← hg t ht]
  ring

theorem sub (hf : RegularAt P A f) (hg : RegularAt P A g) :
    RegularAt P A (fun t => f t - g t) :=
  (hf.add ((const (-1)).mul hg)).congr (fun _ _ => by ring)

theorem sum {I : Type*} (S : Finset I) (u : I → PoleVector K → K)
    (h : ∀ i ∈ S, RegularAt P A (u i)) :
    RegularAt P A (fun t => ∑ i ∈ S, u i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using (const (P := P) (A := A) 0)
  | @insert i S hi ih =>
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).congr
      (fun t _ => by rw [Finset.sum_insert hi])

theorem cancel (B : Form K) (hB : OnPlane A (poly B))
    (hf : RegularAt P A (fun t => B t * f t)) : RegularAt P A f := by
  obtain ⟨D,N,hD,h⟩ := hf
  exact ⟨D*poly B,N,plane_product hD hB,fun t ht => by rw [map_mul,poly_eval,mul_assoc,h t ht]⟩

theorem eval_zero (h : RegularAt P A f) (hd : R21.Joint.Dense P)
    (N : MvPolynomial (Fin 3) K) (he : ∀ t, P t → A t * f t = eval t N)
    (t : PoleVector K) (ht : A t = 0) : eval t N = 0 := by
  obtain ⟨D,M,hD,hh⟩ := h
  have hz : D*N - poly A*M = 0 := by
    apply dense_poly hd
    intro u hu
    rw [map_sub,map_mul,map_mul,poly_eval,← he u hu,← hh u hu]
    ring
  by_contra hn
  obtain ⟨v,hv,hne⟩ := plane_product hD (show OnPlane A N from ⟨t,ht,hn⟩)
  have hv' := congrArg (eval v) (sub_eq_zero.mp hz)
  rw [map_mul (eval v) (poly A),poly_eval,hv,zero_mul] at hv'
  exact hne hv'

#print axioms cancel
#print axioms eval_zero
end RegularAt
end R21.Pole
