import R21.ZTwoHidden
import R21.TRatioBasis
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

def KilledAt (d : Alg21 K) (η : ProfileCol K) (J : (Mat K)ˣ)
    (a u v : ProfileCol K) (j : Fin 21) (z : Triple (Rows η)) : Prop :=
  z.1.val ⬝ᵥ (d.V j *ᵥ (J.val *ᵥ u)) + z.2.2.val ⬝ᵥ (d.V j *ᵥ (J.val *ᵥ a)) = 0 ∧
  z.1.val ⬝ᵥ (d.V j *ᵥ (J.val *ᵥ v)) + z.2.1.val ⬝ᵥ (d.V j *ᵥ (J.val *ᵥ a)) = 0

theorem not_all_killed [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) (hi : LinearIndependent K ![u,v])
    (j : Fin 21) (hj : d.V j ≠ 0)
    (hk : 3 ≤ finrank K (score d η (J.val *ᵥ a) J u v).ker)
    (hall : ∀ z, score d η (J.val *ᵥ a) J u v z = 0 → KilledAt d η J a u v j z) : False := by
  have ha : a ≠ 0 := fun e => hya (by rw [e,dotProduct_zero])
  have hx : J.val *ᵥ a ≠ 0 := fun e => ha
    ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (e.trans (mulVec_zero _).symm))
  have hd : finrank K (Rows η) = 2 := Nat.add_right_cancel (finrank_coordinateHyperplane_add_one η hn)
  obtain ⟨_,⟨D,R,he,hli⟩,hs⟩ := rank_three _ hd (strict_score hn core hf _ hx J u v hi) hk
  have hz := hall _ he
  simp only [KilledAt,Submodule.coe_zero,zero_dotProduct,zero_add] at hz
  have hi' : LinearIndependent K ![D.val,R.val] := by
    have h' := hli.map' (coordinateHyperplane η).subtype
      (LinearMap.ker_eq_bot.mpr (coordinateHyperplane η).subtype_injective)
    rwa [show (coordinateHyperplane η).subtype ∘ ![D,R] = ![D.val,R.val] by
      funext i;fin_cases i <;> rfl] at h'
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η D.val R.val (d.V j *ᵥ (J.val *ᵥ a)) hn D.property R.property hi'
    (by rw [dotProduct_comm];exact hz.2) (by rw [dotProduct_comm];exact hz.1)
  have kill (w : ProfileCol K) (hw : η ⬝ᵥ w = 0) :
      w ⬝ᵥ (d.V j *ᵥ (J.val *ᵥ u)) = 0 ∧ w ⬝ᵥ (d.V j *ᵥ (J.val *ᵥ v)) = 0 := by
    obtain ⟨b,c,hb⟩ := hs ⟨w,hw⟩
    have h' := hall _ hb
    have hb' : b.val ⬝ᵥ η = 0 := (dotProduct_comm _ _).trans b.property
    have hc' : c.val ⬝ᵥ η = 0 := (dotProduct_comm _ _).trans c.property
    simpa only [KilledAt,hr,dotProduct_smul,hb',hc',smul_zero,add_zero] using h'
  obtain ⟨B,h0,h1,h2⟩ := make_basis u v a (dotProductBilin K K y) hu hv hya hi
  have hz' (w : ProfileCol K) (hw : η ⬝ᵥ w = 0) (z : ProfileCol K) : w ⬝ᵥ (d.V j *ᵥ z) = 0 := by
    let t := (↑(J⁻¹) : Mat K) *ᵥ z
    have ht : z = J.val *ᵥ t := by unfold t;rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    rw [ht,expand_basis B t,h0,h1,h2]
    simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,hr,
      (kill w hw).1,(kill w hw).2,show w ⬝ᵥ η = 0 from (dotProduct_comm _ _).trans hw,
      smul_zero,zero_add]
  have all (z : ProfileCol K) : d.V j *ᵥ z ∈ K ∙ η := by
    obtain ⟨s,hz⟩ := two_q_annihilators_detect_line η h f (d.V j *ᵥ z) hn hp.1 hp.2.1 hp.2.2.1
      (by rw [dotProduct_comm];exact hz' h hp.1 z) (by rw [dotProduct_comm];exact hz' f hp.2.1 z)
    exact Submodule.mem_span_singleton.mpr ⟨s,hz.symm⟩
  have hne := avoid_single d η hg j η (fun z => by simpa using all z)
  apply hj
  ext i k
  have he' : d.V j *ᵥ Pi.single k 1 = 0 := by
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (all (Pi.single k 1))
    by_cases hs0 : s = 0
    · rw [← hs,hs0,zero_smul]
    exact (hne ⟨s⁻¹ • Pi.single k 1,by
      change d.V j *ᵥ _ = η
      rw [mulVec_smul,← hs,inv_smul_smul₀ hs0]⟩).elim
  simpa [mulVec,dotProduct,Pi.single_apply] using congrFun he' i

#print axioms not_all_killed
end R21.Terminal
