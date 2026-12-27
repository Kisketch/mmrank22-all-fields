import R21.TSemisimple
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem col_many (L : List (Alg21 K)) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ d ∈ L,
      ∀ η, MvPolynomial.eval η q ≠ 0 → ColGeneral d η := by
  induction L with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons a L ih =>
    obtain ⟨p,hp,ha⟩ := col_open a
    obtain ⟨q,hq,hL⟩ := ih
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    intro d hd η h
    rw [map_mul] at h
    rcases List.mem_cons.mp hd with rfl|h'
    · exact ha η (left_ne_zero_of_mul h)
    · exact hL d h' η (right_ne_zero_of_mul h)


def Prepared (d : Alg21 K) (η : ProfileCol K) : Prop :=
  Ready d η ∧ ColGeneral d η

def Coupled (a : Alg21 K) (η : ProfileCol K) : Prop :=
  Joint241 a η ∧ ∀ d ∈ orbit a, Chart d η

def Remaining (a : Alg21 K) (p : MvPolynomial (Fin 3) K) : Prop :=
  p ≠ 0 ∧ (∀ η, OpenAt p η → η ≠ 0 ∧ ∀ d ∈ orbit a, Prepared d η) ∧
  ((∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨
    (∀ η, OpenAt p η → Coupled a η))

theorem prepared_open [IsAlgClosed K] (a : Alg21 K) :
    ∃ p : MvPolynomial (Fin 3) K, Remaining a p := by
  obtain ⟨p,hp,hs,hcase⟩ := dichotomy a
  obtain ⟨q,hq,hc⟩ := col_many (orbit a)
  have hpair (η) (h : OpenAt (p*q) η) : OpenAt p η ∧ OpenAt q η := by
    unfold OpenAt at h ⊢
    rw [map_mul] at h
    exact mul_ne_zero_iff.mp h
  have hall (η) (h : OpenAt (p*q) η) : η ≠ 0 ∧ ∀ d ∈ orbit a, Prepared d η := by
    obtain ⟨h1,h2⟩ := hpair η h
    exact ⟨(hs η h1).1,fun d hd => ⟨(hs η h1).2 d hd,hc d hd η h2⟩⟩
  refine ⟨p*q,mul_ne_zero hp hq,hall,?_⟩
  rcases hcase with ⟨d,hd,hgap⟩|hj
  · exact Or.inl ⟨d,hd,fun η h => hgap η (hpair η h).1⟩
  right
  intro η h
  have hi := hj η (hpair η h).1
  obtain ⟨hn,hh⟩ := hall η h
  refine ⟨hi,fun d hd => ?_⟩
  exact make_chart d η hn (hh d hd).2 (hh d hd).1 (hi.1 d hd).1

theorem over_fields (K : Type*) [Field K] (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B*A = ∑ i, (trace (U i*A) * trace (V i*B)) • W i) :
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K),
      Remaining ((show Exact21 U V W from h).asAlgorithm.map
        (algebraMap K (AlgebraicClosure K))) p :=
  prepared_open _

theorem choose_column [Infinite K] (a : Alg21 K) (p : MvPolynomial (Fin 3) K)
    (h : Remaining a p) (q : MvPolynomial (Fin 3) K) (hq : q ≠ 0) :
    ∃ η, OpenAt p η ∧ OpenAt q η := by
  obtain ⟨η,hη⟩ : ∃ η, MvPolynomial.eval η (p*q) ≠ 0 := by
    by_contra! h0
    exact mul_ne_zero h.1 hq (MvPolynomial.funext (by simpa using h0))
  rw [map_mul] at hη
  exact ⟨η,mul_ne_zero_iff.mp hη⟩

#print axioms prepared_open
#print axioms over_fields
#print axioms choose_column
end R21.Joint
