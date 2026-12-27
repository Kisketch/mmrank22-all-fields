import R21.HMixedMotion
set_option autoImplicit false
set_option maxHeartbeats 730000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K]

def Germ (P : ProfileCol K → Prop) (p : ProfileCol K)
    (f : ProfileCol K → K) (a : K) : Prop :=
  ∃ D N : MvPolynomial (Fin 3) K, eval p D ≠ 0 ∧ eval p N = eval p D * a ∧
    ∀ t, P t → eval t D * f t = eval t N

namespace Germ
variable {P : ProfileCol K → Prop} {p : ProfileCol K}
  {f g : ProfileCol K → K} {a b : K}

theorem reg (h : GD.Regular f) : Germ P p f (f p) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨1,N,by simp,by simp [hN],fun t _ => by simp [hN]⟩

theorem const (x : K) : Germ P p (fun _ => x) x := reg (GD.Regular.const x)
theorem lin (A : Form K) : Germ P p A (A p) := reg (GD.Regular.lin _)

theorem congr (h : Germ P p f a) (he : ∀ t, P t → f t = g t) : Germ P p g a := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  exact ⟨D,N,hD,hN,fun t ht => by rw [← he t ht,hh t ht]⟩

theorem mul (hf : Germ P p f a) (hg : Germ P p g b) :
    Germ P p (fun t => f t * g t) (a*b) := by
  obtain ⟨D,N,hD,hN,hf⟩ := hf
  obtain ⟨E,M,hE,hM,hg⟩ := hg
  refine ⟨D*E,N*M,by rw [map_mul];exact mul_ne_zero hD hE,?_,?_⟩
  · rw [map_mul,map_mul,hN,hM,mul_mul_mul_comm]
  intro t ht
  rw [map_mul,map_mul,← hf t ht,← hg t ht,mul_mul_mul_comm]

theorem add (hf : Germ P p f a) (hg : Germ P p g b) :
    Germ P p (fun t => f t + g t) (a+b) := by
  obtain ⟨D,N,hD,hN,hf⟩ := hf
  obtain ⟨E,M,hE,hM,hg⟩ := hg
  refine ⟨D*E,N*E+M*D,by rw [map_mul];exact mul_ne_zero hD hE,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,hN,hM];ring
  intro t ht
  rw [map_mul,map_add,map_mul,map_mul,← hf t ht,← hg t ht]
  ring

theorem sub (hf : Germ P p f a) (hg : Germ P p g b) :
    Germ P p (fun t => f t - g t) (a-b) := by
  rw [show a-b = a + (-1)*b by ring]
  exact (hf.add ((const (-1)).mul hg)).congr (fun _ _ => by ring)

theorem solve (hf : Germ P p f a) (hg : Germ P p g b) (ha : a ≠ 0)
    (u : ProfileCol K → K) (he : ∀ t, P t → f t * u t = g t) : Germ P p u (b/a) := by
  obtain ⟨D,N,hD,hN,hf⟩ := hf
  obtain ⟨E,M,hE,hM,hg⟩ := hg
  refine ⟨N*E,D*M,by rw [map_mul,hN];exact mul_ne_zero (mul_ne_zero hD ha) hE,?_,?_⟩
  · rw [map_mul,map_mul,hN,hM];field_simp
  intro t ht
  rw [map_mul,map_mul,← hf t ht,← hg t ht,← he t ht]
  ring

theorem value (hf : Germ P p f a) (hd : R21.Joint.Dense P) (hr : GD.Regular f) : f p = a := by
  obtain ⟨D,N,hD,hN,hh⟩ := hf
  obtain ⟨C,hC⟩ := hr
  have he : D*C-N = 0 := dense_poly hd _ (by intro t ht;rw [map_sub,map_mul,hC,hh t ht,sub_self])
  apply mul_left_cancel₀ hD
  rwa [← hC,← map_mul,sub_eq_zero.mp he]

#print axioms solve
#print axioms value
end Germ
end R21.Solo
