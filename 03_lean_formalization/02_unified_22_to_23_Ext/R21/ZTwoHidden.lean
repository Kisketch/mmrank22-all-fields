import R21.ZOutside
import MMRank.QuadraticThreeRay
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

def axisSet (d : Alg21 K) (η y : ProfileCol K) : Set (Fin 21) :=
  {i | d.U i *ᵥ η ∈ K ∙ y}

def Hidden (d : Alg21 K) (η y : ProfileCol K) : Prop :=
  ∀ i, d.U i *ᵥ η ∈ K ∙ y → ∀ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η i T ∈ K ∙ η

theorem two_hidden (hn : η ≠ 0) (hg : W72Generic d η) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hya : y ⬝ᵥ a ≠ 0) (hax : AxisForm d η J a y)
    (b : PhysicalAtom d) (hb : a ⬝ᵥ b.first = 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (hh : Hidden d η y) : (axisSet d η y).ncard ≤ 2 := by
  have hy : y ≠ 0 := fun h => hya (by rw [h,zero_dotProduct])
  obtain ⟨w,s,hs,htr⟩ := GD.square_word hn ht J a y hya hax
  have hw : input d η a * w.val ≠ 0 := by
    intro he
    have hx : d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η a) = 0 :=
      d.gamma_injective ((d.gamma_conductorMatrix _ w (hyperplaneInput η a)).trans
        (he.trans (map_zero _).symm))
    obtain ⟨t,ht'⟩ := exists_dotProduct_eq_one _ hy
    have hz := htr (vecMulVec (J.val *ᵥ t) t)
    rw [hx,Matrix.mul_zero,trace_zero,vecMulVec_mulVec,op_smul_eq_smul,ht',one_smul,
      mulVec_mulVec,Units.inv_mul,one_mulVec,ht',mul_one] at hz
    exact hs hz.symm
  obtain ⟨j,hj,hj',hjn⟩ := outside_support hn core hf ht a y b hb w hw
  let I := axisSet d η y
  choose v hv using fun i : I => GD.invisible hn hg core hf J a y hy hax w s hs htr
    i.val i.property (hh i.val i.property)
  let R := fun i => readForm (d.U i) a
  have hread (i : I) := separate_read d η hn w a (v i) hli i.val (hv i)
  have hli' : LinearIndependent K v := by
    apply MMRank.linearIndependent_of_separating_forms v (fun i => R i.val)
    · intro i k hk
      exact (hread k).2 _ (GD.seen_word hn w a (v i) hli i.val (hv i))
        (fun h => hk (Subtype.ext h.symm))
    exact fun i => (hread i).1
  have hl : Submodule.span K (Set.range v) ≤ (R j).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr ((hread i).2 j hj (fun h => hjn (h.symm ▸ i.property)))
  have hlt : (R j).ker < ⊤ :=
    lt_of_le_not_ge le_top (fun h => hj' (LinearMap.mem_ker.mp (h (show η ∈ (⊤ : Submodule K (ProfileCol K)) from Submodule.mem_top))))
  have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt hl hlt)
  rw [finrank_span_eq_card hli',finrank_top,show finrank K (ProfileCol K) = 3 by simp [ProfileCol]] at hdim
  change I.ncard ≤ 2
  rw [Set.fintypeCard_eq_ncard] at hdim
  omega

#print axioms two_hidden
end R21.Terminal
