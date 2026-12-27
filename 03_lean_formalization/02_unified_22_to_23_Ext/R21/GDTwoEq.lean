import R21.GDHit
import R21.GDSmall
import R21.GDCompare

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem seen_word (hn : η ≠ 0) (w : firstD d η) (a v : ProfileCol K)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (k : Fin 21) (h : ∀ T, d.toCoefficients.physicalContraction η k T =
      trace (T * d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a)) • v) :
    w.val k ≠ 0 := by
  let Q := d.toCoefficients.physicalContraction η
  let c := fun i => w.val i * d.toCoefficients.alpha (vecMulVec v a) i
  have he : ∑ i, c i • Q i = Q k := by
    apply LinearMap.ext
    intro T
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    exact (d.physicalContraction_weighted_reconstruction η hn w a v T).trans (h T).symm
  have hz : ∑ i, (c i - if i = k then (1 : K) else 0) • Q i = 0 := by
    have hadd (i : Fin 21) : (c i - if i = k then (1 : K) else 0) • Q i =
        c i • Q i - (if i = k then (1 : K) else 0) • Q i := by
      apply LinearMap.ext
      intro T
      funext j
      simp only [LinearMap.smul_apply,LinearMap.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sub_mul]
    rw [Finset.sum_congr rfl (fun i _ => hadd i), Finset.sum_sub_distrib,he,sub_eq_zero,Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hh := Fintype.linearIndependent_iff.mp hli _ hz k
  intro h0
  simp [c,h0] at hh

theorem K12 (hn : η ≠ 0) (hg : W72Generic d η) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ) (hax : AxisForm d η J a y)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (hdir : MatrixDirectionGeneric d.U η) (ξ : Fin 21) (hξ : 2 ≤ (d.U ξ).rank)
    (hξy : d.U ξ *ᵥ η ∈ K ∙ y)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (hi : LinearIndependent K ![u,v]) :
    3 ≤ finrank K (score d η (J.val *ᵥ a) J u v).ker := by
  by_cases hh : ∃ i, d.U i *ᵥ η ∈ K ∙ y ∧
      ∃ T ∈ traceComplement (envelope d η), d.toCoefficients.physicalContraction η i T ∉ K ∙ η
  · obtain ⟨i,hi',hx⟩ := hh
    exact high_read hn ht J a y u v hax hu hv i hi' hx
  push Not at hh
  refine singleton_bound hn core hf ht J a y h f ζ hya hp hax u v hu hv hi ξ ?_
  intro i hi'
  by_contra hne
  have hy : y ≠ 0 := fun e => hya (by rw [e,zero_dotProduct])
  have he := same_axis hn core hf hdir ξ hξ i y hξy hi'
  obtain ⟨w,s,hs,htr⟩ := square_word hn ht J a y hya hax
  obtain ⟨r,hr⟩ := invisible hn hg core hf J a y hy hax w s hs htr ξ hξy (hh ξ hξy)
  obtain ⟨z,hz⟩ := invisible hn hg core hf J a y hy hax w s hs htr i hi' (hh i hi')
  obtain ⟨hr1,hr2⟩ := separate_read d η hn w a r hli ξ hr
  have hwi := seen_word hn w a z hli i hz
  exact hr1 (by rw [he];exact hr2 i hwi hne)

theorem two_equations [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ) (hax : AxisForm d η J a y)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (hdir : MatrixDirectionGeneric d.U η) (ξ : Fin 21) (hξ : 2 ≤ (d.U ξ).rank)
    (hξy : d.U ξ *ᵥ η ∈ K ∙ y) (b₁ b₂ : ProfileCol K)
    (h1 : y ⬝ᵥ b₁ = 0) (h2 : y ⬝ᵥ b₂ = 0) (hi : LinearIndependent K ![b₁,b₂]) :
    Eqs d η (J.val *ᵥ a) J f b₁ b₂ := by
  have ha : a ≠ 0 := fun e => hya (by rw [e,dotProduct_zero])
  have hx : J.val *ᵥ a ≠ 0 := fun e =>
    ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (e.trans (mulVec_zero _).symm))
  have hk := K12 hn hg core hf ht J a y h f ζ hya hp hax hli hdir ξ hξ hξy b₁ b₂ h1 h2 hi
  exact (extract hn core hf _ hx J b₁ b₂ f hi hp.2.1 hk).2

#print axioms K12
#print axioms two_equations
end R21.GD


