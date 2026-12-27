import R21.TMovingPlane
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem anchor_kills (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    {k j : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (hj : j ∈ c.support) (hne : j ≠ k) :
    d.V j *ᵥ e.first = 0 := by
  have h0 := c.weighted_product ⟨k,hk⟩ ⟨j,hj⟩
  rw [if_neg (fun h => hne (congrArg Subtype.val h)),zero_smul] at h0
  have hz : d.V j * d.W k = 0 := (smul_eq_zero.mp h0).resolve_left hk
  obtain ⟨v,hv⟩ := e.exists_basis
  let t : e.support := ⟨k,he⟩
  have hh : d.W k = vecMulVec e.first (v t) := hv t
  rw [hh,mul_vecMulVec] at hz
  exact ((outerProduct_eq_zero_iff _ _).mp hz).resolve_right (v.ne_zero t)

theorem second_line (c : PhysicalAtom d.rotate) {j : Fin 21} (hj : j ∈ c.support)
    (J : (Mat K)ˣ) (a y l : ProfileCol K) (hya : y ⬝ᵥ a ≠ 0)
    (hl : l ≠ 0) (hyl : y ⬝ᵥ l = 0)
    (ha : d.V j *ᵥ (J.val *ᵥ a) = 0) (hk : d.V j *ᵥ (J.val *ᵥ l) = 0)
    (z : ProfileCol K) (hz : y ⬝ᵥ z = 0) (hv : d.V j *ᵥ (J.val *ᵥ z) = 0) :
    ∃ q : K, z = q • l := by
  obtain ⟨v,hv'⟩ := c.exists_basis
  let t : c.support := ⟨j,hj⟩
  let g := v t ᵥ* J.val
  have hg : g ≠ 0 := by
    intro h0
    have h' := congrArg (fun r => r ᵥ* (↑(J⁻¹) : Mat K)) h0
    unfold g at h'
    rw [vecMul_vecMul,Units.mul_inv,vecMul_one,zero_vecMul] at h'
    exact v.ne_zero t h'
  have hV : d.V j = vecMulVec c.first (v t) := hv' t
  have kill (r) (h : d.V j *ᵥ (J.val *ᵥ r) = 0) : g ⬝ᵥ r = 0 := by
    rw [hV,vecMulVec_mulVec,op_smul_eq_smul] at h
    unfold g
    rw [← dotProduct_mulVec]
    exact (smul_eq_zero.mp h).resolve_right c.first_ne_zero
  have hi : LinearIndependent K ![y,g] := by
    rw [linearIndependent_fin2]
    refine ⟨hg,?_⟩
    intro r hr
    change r • g = y at hr
    exact hya (by rw [← hr,smul_dotProduct,kill a ha,smul_zero])
  exact two_q_annihilators_detect_line l y g z hl (by rwa [dotProduct_comm])
    (by rw [dotProduct_comm];exact kill l hk) hi (by rwa [dotProduct_comm])
    (by rw [dotProduct_comm];exact kill z hv)

#print axioms anchor_kills
#print axioms second_line
end R21.Pole
