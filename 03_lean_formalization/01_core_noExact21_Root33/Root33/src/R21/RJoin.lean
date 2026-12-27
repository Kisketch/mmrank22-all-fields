import R21.PGood
import R21.S2Final
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Route
variable {K : Type*} [Field K]

theorem no34 (d : Alg21 K) : ¬ ThreeFour d := by
  rintro ⟨p,s,q,t,hp,hq,hi,hd,h3,h4⟩
  have h : Exact21 d.U d.V d.W := d.exact_formula
  exact h.no_three_four p s q t hp.1 hp.2.1 hq.1 hq.2.1 hi hd h3 h4
    (fun i h => hp.2.2.1 i h) (fun i h => hq.2.2.1 i h)

theorem good_many (L : List (Alg21 K)) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ d ∈ L,
      ∀ η, MvPolynomial.eval η q ≠ 0 → Good d η := by
  induction L with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons a L ih =>
    obtain ⟨p,hp,ha⟩ := good_open a
    obtain ⟨q,hq,hL⟩ := ih
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    intro d hd η h
    rw [map_mul] at h
    rcases List.mem_cons.mp hd with rfl|h'
    · exact ha η (left_ne_zero_of_mul h)
    · exact hL d h' η (right_ne_zero_of_mul h)

def Ready (d : Alg21 K) (η : ProfileCol K) : Prop :=
  AtColumn d η ∧ Good d η

def Gap350 (d : Alg21 K) (η : ProfileCol K) : Prop :=
  profile d η = (3,5,0) ∧ ¬ Two d

def OpenAt (p : MvPolynomial (Fin 3) K) (η : ProfileCol K) : Prop :=
  MvPolynomial.eval η p ≠ 0

theorem dichotomy [IsAlgClosed K] (a : Alg21 K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧
      (∀ η, OpenAt p η → η ≠ 0 ∧ ∀ d ∈ orbit a, Ready d η) ∧
      ((∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨
        (∀ η, OpenAt p η → Joint241 a η)) := by
  obtain ⟨q,hq,hr⟩ := residual_open a
  obtain ⟨r,hr0,hh⟩ := good_many (orbit a)
  obtain ⟨s,hs0,hs⟩ := simultaneous (reduced_of_row seven_rows) (orbit a)
  let p := (q*r)*s
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero hq hr0) hs0
  have split (η) (hn : OpenAt p η) : OpenAt q η ∧ OpenAt r η ∧ OpenAt s η := by
    unfold OpenAt p at hn
    rw [map_mul,map_mul] at hn
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hn),
      right_ne_zero_of_mul (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩
  have allc (η) (hn : OpenAt p η) : η ≠ 0 ∧ ∀ d ∈ orbit a, Ready d η := by
    obtain ⟨hq',hr',_⟩ := split η hn
    obtain ⟨he,ha,_⟩ := hr η hq'
    exact ⟨he,fun d hd => ⟨ha d hd,hh d hd η hr'⟩⟩
  refine ⟨p,hp,allc,?_⟩
  by_cases hw : ∃ d ∈ orbit a, ∃ η, OpenAt p η ∧ Gap350 d η
  · obtain ⟨d,hd,η,hn,h350,hno⟩ := hw
    obtain ⟨t,_,ht⟩ := hs d hd
    refine Or.inl ⟨d,hd,fun ξ hξ => ⟨?_,hno⟩⟩
    exact ((ht ξ (split ξ hξ).2.2).2.1.trans (ht η (split η hn).2.2).2.1.symm).trans h350
  right
  intro η hn
  obtain ⟨he,ha,hres⟩ := hr η (split η hn).1
  rcases hres with ⟨d,hd,hgap⟩|⟨d,hd,h241,hno,_⟩|⟨d,_,h34⟩|hjoint
  · exact (hw ⟨d,hd,η,hn,hgap⟩).elim
  · exact (hno (anchor_241 d η he ((allc η hn).2 d hd).2 (ha d hd) h241)).elim
  · exact (no34 d h34).elim
  · exact hjoint

theorem all_fields {U V W : Terms K} (h : Exact21 U V W) :
    let a := h.asAlgorithm.map (algebraMap K (AlgebraicClosure K))
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), p ≠ 0 ∧
      (∀ η, OpenAt p η → η ≠ 0 ∧ ∀ d ∈ orbit a, Ready d η) ∧
      ((∃ d ∈ orbit a, ∀ η, OpenAt p η → Gap350 d η) ∨
        (∀ η, OpenAt p η → Joint241 a η)) :=
  dichotomy _

#print axioms no34
#print axioms dichotomy
#print axioms all_fields
end R21.Route
