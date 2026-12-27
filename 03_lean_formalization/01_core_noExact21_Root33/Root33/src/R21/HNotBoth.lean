import R21.HAxes
import R21.HAvoid
import R21.HSpoke
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Data
variable (H : Data d c e ξ i η)

theorem basis_S {k j : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (hj : j ∈ c.support) (hjk : j ≠ k) (hji : j ≠ i)
    (hs : c.last ⬝ᵥ (d.U j *ᵥ η) ≠ 0) :
    ∃ B : Basis (Fin 3) K (ProfileCol K), B 0 = H.inputAxis ∧ B 1 = e.first ∧ B 2 = H.secondAxis := by
  have ht : d.V i *ᵥ e.first = 0 := anchor_kills c e hk he H.hi (H.cross_label_ne hk he)
  have hx : LinearIndependent K ![H.inputAxis,e.first] := by
    rw [linearIndependent_fin2]
    refine ⟨e.first_ne_zero,?_⟩
    intro r hr
    change r • e.first = H.inputAxis at hr
    have hn : d.V i *ᵥ H.inputAxis ≠ 0 := H.hxi
    exact hn (by rw [← hr,mulVec_smul,ht,smul_zero])
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ (H.anchor_active j hj hs)
  apply make_basis H.inputAxis e.first H.secondAxis (readForm (d.V j) z) _ _ _ hx
  · change z ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0
    rw [show d.V j *ᵥ H.inputAxis = 0 from H.hkill j hj hji,dotProduct_zero]
  · change z ⬝ᵥ (d.V j *ᵥ e.first) = 0
    rw [anchor_kills c e hk he hj hjk,dotProduct_zero]
  · change z ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0
    rw [hz];exact one_ne_zero

theorem from_zero (j : Fin 21) (ha : H.a ⬝ᵥ (d.U j *ᵥ η) ≠ 0)
    (hx : d.V j *ᵥ H.inputAxis = 0) (v : ProfileCol K) : H.h ⬝ᵥ (d.V j *ᵥ v) = 0 := by
  change d.V j *ᵥ (H.J.val *ᵥ H.a) = 0 at hx
  have hh := H.raw_pair.2.2.2 j H.a
  rw [hx,dotProduct_zero,dotProduct_zero,mul_zero,zero_add] at hh
  have h0 := (mul_eq_zero.mp hh.symm).resolve_left ha
  have ht := H.raw_pair.2.2.2 j ((↑(H.J⁻¹) : Mat K) *ᵥ v)
  rwa [show H.J.val *ᵥ ((↑(H.J⁻¹) : Mat K) *ᵥ v) = v by rw [mulVec_mulVec,Units.mul_inv,one_mulVec],
    hx,dotProduct_zero,mul_zero,add_zero,h0,mul_zero] at ht

theorem not_both (B : Basis (Fin 3) K (ProfileCol K)) (hb0 : B 0 = H.inputAxis)
    (hb1 : B 1 = e.first) (hb2 : B 2 = H.secondAxis) (j k : Fin 21)
    (hi : LinearIndependent K ![d.V j,d.V k])
    (ha : H.a ⬝ᵥ (d.U j *ᵥ η) ≠ 0) (ha' : H.a ⬝ᵥ (d.U k *ᵥ η) ≠ 0)
    (hj : d.V j *ᵥ H.inputAxis = 0) (hk : d.V k *ᵥ H.inputAxis = 0)
    (hs : d.V j *ᵥ H.secondAxis = 0) (hs' : d.V k *ᵥ H.secondAxis = 0)
    (hg : ((d.V j *ᵥ e.first) ⨯₃ (d.V k *ᵥ e.first)) ≠ 0 →
      ((d.V j *ᵥ e.first) ⨯₃ (d.V k *ᵥ e.first)) ⬝ᵥ η ≠ 0) : False := by
  have hin (M : Mat K) (h0 : M *ᵥ H.inputAxis = 0) (h1 : M *ᵥ e.first = 0) (h2 : M *ᵥ H.secondAxis = 0) :
      M = 0 := by
    have hh : M.mulVecLin = 0 := by
      apply B.ext
      intro t
      fin_cases t
      · change M *ᵥ B 0 = 0;rw [hb0,h0]
      · change M *ᵥ B 1 = 0;rw [hb1,h1]
      · change M *ᵥ B 2 = 0;rw [hb2,h2]
    ext r t
    have he := congrFun (DFunLike.congr_fun hh (Pi.single t 1)) r
    change (M *ᵥ Pi.single t 1) r = 0 at he
    simpa [mulVec,dotProduct,Pi.single_apply] using he
  have hli : LinearIndependent K ![d.V j *ᵥ e.first,d.V k *ᵥ e.first] := by
    apply LinearIndependent.pair_iff.mpr
    intro r s he
    apply LinearIndependent.pair_iff.mp hi r s
    apply hin
    · rw [add_mulVec,smul_mulVec,smul_mulVec,hj,hk,smul_zero,smul_zero,zero_add]
    · rw [add_mulVec,smul_mulVec,smul_mulVec];exact he
    · rw [add_mulVec,smul_mulVec,smul_mulVec,hs,hs',smul_zero,smul_zero,zero_add]
  have hn : H.h ≠ 0 := H.hp.2.2.1.ne_zero 0
  exact quotient_independent _ _ _ (hg (crossProduct_ne_zero_iff_linearIndependent.mpr hli))
    H.h hn H.hp.1 (H.from_zero j ha hj _) (H.from_zero k ha' hk _)

#print axioms basis_S
#print axioms from_zero
#print axioms not_both
end Data
end R21.Solo
