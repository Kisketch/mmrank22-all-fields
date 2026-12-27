import R21.EightTable
import R21.Points
import MMRank.PointTestRecalibration

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21
variable {K : Type*} [Field K]

namespace Pure

theorem Test.rescale {a : Alg21 K} {p s : ProfileCol K} (h : Test a p s)
    (u : Fin 21 → Kˣ) : Test (a.rescale u) p s := by
  obtain ⟨hp,hs,hc,hlo,hup⟩ := h
  refine ⟨hp,hs,?_,?_⟩
  · intro i hi
    have hi' : i ∈ {j | (a.rescale u).toCoefficients.gamma (vecMulVec p s) j ≠ 0} := hi
    rw [a.gamma_rescale_support] at hi'
    exact (fixedColumnSpace (Q := Fin 3) p).smul_mem (↑((u i)⁻¹) : K) (hc i hi')
  · rw [a.gamma_rescale_support]
    exact ⟨hlo,hup⟩

theorem Two.rescale {a : Alg21 K} (h : Two a) (u : Fin 21 → Kˣ) : Two (a.rescale u) := by
  obtain ⟨p,s,q,t,hp,hq,hi,hd,hcap⟩ := h
  refine ⟨p,s,q,t,hp.rescale u,hq.rescale u,hi,?_⟩
  rw [a.gamma_rescale_support,a.gamma_rescale_support]
  exact ⟨hd,hcap⟩

theorem equal_original (a : Alg21 K) (η : ProfileCol K)
    (u : Fin 21 → Kˣ) (c : (a.rescale u).NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η)
    (hd : 2 ≤ (profile a η).1) (he : (profile a η).2.1 = (profile a η).1) : Two a := by
  rw [← profile_preserved a η u] at hd he
  simp only [profile] at hd he
  rw [← hf] at hd he
  have h := (equal_two (a.rescale u) c hd he).rescale (fun i => (u i)⁻¹)
  rw [rescale_inverse] at h
  exact h

theorem cases_of_eight (a : Alg21 K) (η : ProfileCol K)
    (h : Eight (profile a η))
    (u : Fin 21 → Kˣ) (c : (a.rescale u).NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) :
    Two a ∨ profile a η = (3,5,0) ∨ profile a η = (2,4,1) := by
  by_cases h1 : profile a η = (3,5,0)
  · exact Or.inr (Or.inl h1)
  by_cases h2 : profile a η = (2,4,1)
  · exact Or.inr (Or.inr h2)
  left
  apply equal_original a η u c hf
  all_goals
    simp only [Eight,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h <;> first | contradiction | (rw [h] <;> decide)

def labels (a : Alg21 K) (p s : ProfileCol K) : Set (Fin 21) :=
  {i | a.toCoefficients.gamma (vecMulVec p s) i ≠ 0}

theorem Two.ordered {a : Alg21 K} (h : Two a) :
    ∃ p s q t, Test a p s ∧ Test a q t ∧ (∀ c : K, q ≠ c • p) ∧
      Disjoint (labels a p s) (labels a q t) ∧ (labels a p s).ncard = 3 ∧
      ((labels a q t).ncard = 3 ∨ (labels a q t).ncard = 4) := by
  obtain ⟨p,s,q,t,hp,hq,hi,hd,hcap⟩ := h
  obtain ⟨hp3,hp4⟩ := hp.2.2.2
  obtain ⟨hq3,hq4⟩ := hq.2.2.2
  by_cases h3 : (labels a p s).ncard = 3
  · refine ⟨p,s,q,t,hp,hq,hi,hd,h3,?_⟩
    unfold labels
    omega
  refine ⟨q,t,p,s,hq,hp,?_,hd.symm,?_,?_⟩
  · intro b hb
    have hn : b ≠ 0 := by intro hz; rw [hz,zero_smul] at hb;exact hp.1 hb
    apply hi b⁻¹
    rw [hb,inv_smul_smul₀ hn]
  all_goals unfold labels at h3 ⊢; omega

end Pure

theorem Exact21.six_cases {U V W : Terms K} (h : Exact21 U V W)
    (q : MvPolynomial (Fin 3) (AlgebraicClosure K)) (hq : q ≠ 0) :
    let a := h.asAlgorithm
    ∃ η : ProfileCol (AlgebraicClosure K), η ≠ 0 ∧ MvPolynomial.eval η q ≠ 0 ∧
      ∀ d ∈ [a,a.rotate,a.rotate.rotate,a.reflect,a.rotate.reflect,a.rotate.rotate.reflect],
        let e := d.map (algebraMap K (AlgebraicClosure K))
        (Pure.Two e ∨ profile e η = (3,5,0) ∨ profile e η = (2,4,1)) ∧
        ∃ (u : Fin 21 → (AlgebraicClosure K)ˣ) (c : (e.rescale u).NormalizedHyperplaneCore),
          c.F = coordinateHyperplane η ∧
          SquareDifferentialLength21.SquareFullOnEachSupport (e.rescale u) c := by
  intro a
  obtain ⟨η,hη,hn,hs⟩ := h.same_column_eight q hq
  refine ⟨η,hη,hn,fun d hd => ?_⟩
  obtain ⟨ht,u,c,hf,hsq⟩ := hs d hd
  exact ⟨Pure.cases_of_eight _ η ht u c hf,u,c,hf,hsq⟩

#print axioms Pure.equal_original
#print axioms Pure.Two.ordered
#print axioms Exact21.six_cases
end R21
