import R21.HEigenPair
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i} {H : Data d c e ξ i η}

theorem scalar_pair (r s u m H F G P Q z : K)
    (hs : s ≠ 0) (hu : u ≠ 0)
    (hH : H = m*z) (hG : G = u*z) (hP : P = -s⁻¹ * (Q + r*G))
    (he : u * (r*H+s*F) + m*Q = 0) :
    H = m/u*G ∧ F = m/u*P := by
  constructor
  · rw [hG,hH];field_simp
  rw [hP]
  apply mul_left_cancel₀ (mul_ne_zero hu hs)
  rw [show u*s*(m/u * (-s⁻¹ * (Q+r*G))) = -m * (Q+r*G) by field_simp]
  linear_combination he - u*r*hH + m*r*hG

theorem matched (H : Data d c e ξ i η) (hg : A.Good η)
    (j : Fin 21) (v : K) (hv : v ≠ 0) (he : A.observed j = v • c.first)
    (hj : A.primary j η ≠ 0) (hz : d.V j *ᵥ A.transColumn H = 0)
    (hfs : H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0) :
    Match d H.inputAxis (A.transColumn H) (A.across η) η := by
  let w : PlaneV H.y := ⟨A.across η,A.across_y H hg⟩
  obtain ⟨r,s,hs,hA,hB⟩ := eigen_pair hg j v hv he hj hz hfs
  change H.A w = r • w at hA
  change H.B w = s • w at hB
  let g := H.h + (H.y ⬝ᵥ H.a) • H.f
  let p := (-s⁻¹) • (H.f + r • g)
  have hη : η ⬝ᵥ g = 0 := by
    unfold g
    rw [dotProduct_add,dotProduct_smul,H.hp.1,H.hp.2.1,smul_zero,zero_add]
  refine ⟨g,p,H.h,H.f,pair_ind _ _ H.hp.2.2.1 _ r s hs,H.hp.2.2.1,hη,?_,H.hp.1,H.hp.2.1,?_⟩
  · unfold p
    rw [dotProduct_smul,dotProduct_add,dotProduct_smul,hη,H.hp.2.1,smul_zero,zero_add,smul_zero]
  intro k hk hm
  have hx : A.observed k ≠ 0 := by
    obtain ⟨q,_,hq⟩ := H.x_fixed A.x A.hx A.hW
    intro h0
    exact hk (by rw [hq,mulVec_smul,show d.V k *ᵥ A.x = 0 from h0,smul_zero])
  have hu := effective k hx H
  refine ⟨(A.across η ⬝ᵥ (d.U k *ᵥ η))/(H.a ⬝ᵥ (d.U k *ᵥ η)),div_ne_zero hm hu,?_⟩
  have h1 := H.raw_pair.2.2.2 k (A.across η)
  rw [A.across_y H hg,zero_mul,add_zero] at h1
  have h2 := H.raw_pair.2.2.2 k H.a
  have hG : g ⬝ᵥ (d.V k *ᵥ H.inputAxis) = (H.a ⬝ᵥ (d.U k *ᵥ η)) * ((↑((H.u k)⁻¹) : K) * H.z.val k) := by
    unfold g
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    exact h2
  have hh := H.raw_read w k
  rw [hA,hB] at hh
  simp only [Submodule.coe_smul,mulVec_smul,dotProduct_smul,smul_eq_mul] at hh
  refine scalar_pair r s _ _ _ _ _ _ _ _ hs hu h1 hG ?_ hh
  unfold p
  rw [smul_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]

theorem Match.scale {x Z w : ProfileCol K} (h : Match d x Z w η) (x' Z' : ProfileCol K)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x = a • x') (hZ : Z = b • Z') :
    Match d x' Z' w η := by
  obtain ⟨P,Q,R,S,h1,h2,h3,h4,h5,h6,he⟩ := h
  refine ⟨P,Q,R,S,h1,h2,h3,h4,h5,h6,?_⟩
  intro j hj hm
  obtain ⟨r,hr,hR,hS⟩ := he j (by rw [hx,mulVec_smul];exact smul_ne_zero ha hj) hm
  rw [hx,hZ,mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hR hS
  refine ⟨r*a/b,div_ne_zero (mul_ne_zero hr ha) hb,?_,?_⟩
  · rw [div_mul_eq_mul_div,eq_div_iff hb];linear_combination hR
  rw [div_mul_eq_mul_div,eq_div_iff hb];linear_combination hS

#print axioms scalar_pair
#print axioms matched
#print axioms Match.scale
end Axes
end R21.Solo
