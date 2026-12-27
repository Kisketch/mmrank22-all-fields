import R21.HJet
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K]

namespace Jet
open MvPolynomial

namespace Second
variable {P : ProfileCol K → Prop} {p : ProfileCol K} {f : ProfileCol K → K}

theorem test_line (h : Second P p f) (hd : R21.Joint.Dense P)
    (T : Form K) (ht : T p = 0) (U W : MvPolynomial (Fin 3) K)
    (he : ∀ t, P t → eval t U * T t = f t * eval t W)
    (v : ProfileCol K) :
    ∃ D H : Polynomial K, D.eval 0 ≠ 0 ∧
      D * shift p v U * Polynomial.C (T v) = Polynomial.X * H * shift p v W := by
  obtain ⟨D,N,hD,hN,hf⟩ := h
  have hh : D*U*poly T - N*W = 0 := by
    apply dense_poly hd
    intro t hP
    rw [map_sub,map_mul,map_mul,map_mul,poly_eval,mul_assoc,he t hP,← hf t hP]
    ring
  obtain ⟨H,hH⟩ := hN v
  have h0 := congrArg (shift p v) (sub_eq_zero.mp hh)
  rw [map_mul,map_mul,map_mul,hH,shift_lin,ht,map_zero,zero_add] at h0
  refine ⟨shift p v D,H,by rwa [shift_zero],?_⟩
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
  linear_combination h0

theorem test_zero (h : Second P p f) (hd : R21.Joint.Dense P)
    (T : Form K) (ht : T p = 0) (U W : MvPolynomial (Fin 3) K)
    (he : ∀ t, P t → eval t U * T t = f t * eval t W)
    (v : ProfileCol K) (hv : T v ≠ 0) : eval p U = 0 := by
  obtain ⟨D,H,hD,hh⟩ := h.test_line hd T ht U W he v
  have h0 := congrArg (Polynomial.eval 0) hh
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,
    shift_zero,Polynomial.eval_C,Polynomial.eval_X,zero_mul,zero_mul] at h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hv)).resolve_left hD

theorem test_twice (h : Second P p f) (hd : R21.Joint.Dense P)
    (T L : Form K) (ht : T p = 0) (hl : L p = 0) (U W : MvPolynomial (Fin 3) K)
    (hu : eval p U ≠ 0) (hw : eval p W = 0)
    (he : ∀ t, P t → eval t U * L t * T t = f t * eval t W)
    (v : ProfileCol K) (hv : T v ≠ 0) : L v = 0 := by
  obtain ⟨D,H,hD,hh⟩ := h.test_line hd T ht (U*poly L) W
    (by intro t ht;rw [map_mul,poly_eval,he t ht]) v
  rw [map_mul,shift_lin,hl,map_zero,zero_add] at hh
  have h0 : D * shift p v U * Polynomial.C (L v) * Polynomial.C (T v) = H * shift p v W := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
    linear_combination hh
  have hx := congrArg (Polynomial.eval 0) h0
  simp only [Polynomial.eval_mul,shift_zero,Polynomial.eval_C,hw,mul_zero] at hx
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hv)).resolve_left (mul_ne_zero hD hu)

theorem no_linear (h : Second P p f) (hd : R21.Joint.Dense P)
    (L : Form K) (hl : L p = 0) (he : ∀ t, P t → f t = L t) :
    ∀ t, L t = 0 := by
  intro v
  by_contra hv
  have hh := h.test_zero hd L hl 1 1 (by intro t ht;rw [map_one,one_mul,mul_one,he t ht]) v hv
  exact one_ne_zero ((map_one _).symm.trans hh)

#print axioms test_zero
#print axioms test_twice
#print axioms no_linear
end Second
end Jet
end R21.Solo
