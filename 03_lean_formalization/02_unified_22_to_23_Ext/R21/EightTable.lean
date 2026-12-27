import R21.RowCheck
import R21.Common7

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical

namespace R21

theorem seven_rows {K : Type*} [Field K] [IsAlgClosed K] : SevenRowBound K (Fin 21) :=
  fun alg hl F hF s hs h7 h2 hall => seven_plane_common_row_excluded alg hl F hF s hs h7 h2 hall

theorem no_growth_one {K : Type*} [Field K] [IsAlgClosed K]
    (alg : Alg21 K) (c : alg.NormalizedHyperplaneCore) :
    finrank K (alg.toCoefficients.alphaOn c.F *
      conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn c.F)) ≠
      finrank K (conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn c.F)) + 1 :=
  growth_ne_one_given_row seven_rows alg rfl c (Outside.no_connected_seven alg c)

theorem Exact21.six_eight {K : Type*} [Field K] {U V W : Terms K} (h : Exact21 U V W) :
    let a := h.asAlgorithm
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), p ≠ 0 ∧
      ∀ d ∈ [a,a.rotate,a.rotate.rotate,a.reflect,a.rotate.reflect,a.rotate.rotate.reflect],
        UniformEight (d.map (algebraMap K (AlgebraicClosure K))) p :=
  Exact21.six_eight_of_reduced (reduced_of_row seven_rows) h

theorem Exact21.same_column_eight {K : Type*} [Field K] {U V W : Terms K}
    (h : Exact21 U V W) (q : MvPolynomial (Fin 3) (AlgebraicClosure K)) (hq : q ≠ 0) :
    let a := h.asAlgorithm
    ∃ η : ProfileCol (AlgebraicClosure K), η ≠ 0 ∧ MvPolynomial.eval η q ≠ 0 ∧
      ∀ d ∈ [a,a.rotate,a.rotate.rotate,a.reflect,a.rotate.reflect,a.rotate.rotate.reflect],
        let e := d.map (algebraMap K (AlgebraicClosure K))
        Eight (profile e η) ∧
        ∃ (u : Fin 21 → (AlgebraicClosure K)ˣ) (c : (e.rescale u).NormalizedHyperplaneCore),
          c.F = coordinateHyperplane η ∧
          SquareDifferentialLength21.SquareFullOnEachSupport (e.rescale u) c := by
  intro a
  obtain ⟨p,hp,hall⟩ := h.six_eight
  have hex : ∃ η, MvPolynomial.eval η (p*q) ≠ 0 := by
    by_contra! hz
    exact mul_ne_zero hp hq (MvPolynomial.funext (by simpa using hz))
  obtain ⟨η,hη⟩ := hex
  rw [map_mul] at hη
  have hp' := left_ne_zero_of_mul hη
  obtain ⟨_,_,h0⟩ := hall a (by simp [a])
  refine ⟨η,(h0 η hp').1,right_ne_zero_of_mul hη,fun d hd => ?_⟩
  obtain ⟨t,ht,hh⟩ := hall d hd
  obtain ⟨_,he,hc⟩ := hh η hp'
  exact ⟨he.symm ▸ ht,hc⟩

#print axioms seven_rows
#print axioms no_growth_one
#print axioms Exact21.six_eight
#print axioms Exact21.same_column_eight
end R21

