import R21.HFirstOrder
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K]

namespace Jet
open MvPolynomial

noncomputable def shift (p v : ProfileCol K) :
    MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
  aeval (fun i => Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i))

theorem shift_C (p v : ProfileCol K) (a : K) :
    shift p v (C a) = Polynomial.C a := by
  simp [shift,Polynomial.algebraMap_eq]

theorem shift_zero (p v : ProfileCol K) (N : MvPolynomial (Fin 3) K) :
    (shift p v N).eval 0 = eval p N := by
  induction N using MvPolynomial.induction_on with
  | C a => simp [shift_C]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.eval_mul,hf,map_mul,eval_X]
    simp [shift]

theorem shift_lin (p v : ProfileCol K) (L : Form K) :
    shift p v (poly L) = Polynomial.C (L p) + Polynomial.X * Polynomial.C (L v) := by
  have h (x : ProfileCol K) : L x = ∑ i, x i * L (Pi.single i 1) := by
    have he : (∑ i, x i • (Pi.single i 1 : ProfileCol K)) = x := by
      ext i;simp [Finset.sum_apply,Pi.single_apply]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L he.symm
  rw [poly,map_sum,h p,h v,map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,shift_C,map_mul,map_mul]
  simp [shift,add_mul,mul_assoc] <;> ring

def Second (P : ProfileCol K → Prop) (p : ProfileCol K) (f : ProfileCol K → K) : Prop :=
  ∃ D N : MvPolynomial (Fin 3) K, eval p D ≠ 0 ∧
    (∀ v, Polynomial.X ^ 2 ∣ shift p v N) ∧
    ∀ t, P t → eval t D * f t = eval t N

namespace Second
variable {P : ProfileCol K → Prop} {p : ProfileCol K} {f g : ProfileCol K → K}

theorem congr (h : Second P p f) (he : ∀ t, P t → f t = g t) : Second P p g := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  exact ⟨D,N,hD,hN,fun t ht => by rw [← he t ht,hh t ht]⟩

theorem zero : Second P p (fun _ => 0) :=
  ⟨1,0,by simp,by simp,by simp⟩

theorem add (hf : Second P p f) (hg : Second P p g) :
    Second P p (fun t => f t + g t) := by
  obtain ⟨D,N,hD,hN,hf⟩ := hf
  obtain ⟨E,M,hE,hM,hg⟩ := hg
  refine ⟨D*E,N*E+M*D,by rw [map_mul];exact mul_ne_zero hD hE,?_,?_⟩
  · intro v
    rw [map_add,map_mul,map_mul]
    exact dvd_add (dvd_mul_of_dvd_left (hN v) _) (dvd_mul_of_dvd_left (hM v) _)
  intro t ht
  rw [map_mul,map_add,map_mul,map_mul,← hf t ht,← hg t ht]
  ring

theorem sum {I : Type*} (S : Finset I) (u : I → ProfileCol K → K)
    (h : ∀ i ∈ S, Second P p (u i)) :
    Second P p (fun t => ∑ i ∈ S, u i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (P := P) (p := p))
  | @insert i S hi ih =>
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).congr
      (fun t _ => by rw [Finset.sum_insert hi])

theorem of_pair (L M B : Form K) (a : K) (hl : L p = 0) (hm : M p = 0)
    (hb : B p ≠ 0) (he : ∀ t, P t → B t * f t = a * L t * M t) : Second P p f := by
  refine ⟨poly B,C a * poly L * poly M,by rwa [poly_eval],?_,?_⟩
  · intro v
    rw [map_mul,map_mul,shift_lin,shift_lin,hl,hm,map_zero,zero_add,zero_add]
    exact ⟨shift p v (C a) * Polynomial.C (L v) * Polynomial.C (M v),by ring⟩
  intro t ht
  rw [map_mul,map_mul,poly_eval,poly_eval,poly_eval,eval_C,he t ht]

#print axioms of_pair
#print axioms sum
end Second
end Jet
end R21.Solo
