import R21.HImage
import R21.HEigenRead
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

theorem effective (j : Fin 21) (hv : A.observed j ≠ 0) (H : Data d c e ξ i η) :
    H.a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := by
  intro h0
  have hx := H.dense_in H.a j h0 h0
  obtain ⟨q,hq,he⟩ := H.x_fixed A.x A.hx A.hW
  change d.V j *ᵥ H.inputAxis = 0 at hx
  rw [he,mulVec_smul] at hx
  exact hv ((smul_eq_zero.mp hx).resolve_left hq)

theorem eigen_pair (hg : A.Good η) (j : Fin 21) (v : K) (hv : v ≠ 0)
    (he : A.observed j = v • c.first) (hj : A.primary j η ≠ 0)
    (hz : d.V j *ᵥ A.transColumn H = 0)
    (hfs : H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) ≠ 0) :
    let w : PlaneV H.y := ⟨A.across η,A.across_y H hg⟩
    ∃ r s : K, s ≠ 0 ∧ H.A w = r • w ∧ H.B w = s • w := by
  intro w
  obtain ⟨r,hr⟩ := image_first (H := H) hg w
  obtain ⟨s,hs⟩ := image_second hg j v hv he hj hz hfs w
  have hA : H.A w = r • w := Subtype.ext hr
  have hB : H.B w = s • w := Subtype.ext hs
  have ha : H.a ≠ 0 := fun h => H.ha (by rw [h,dotProduct_zero])
  have hw : w ≠ 0 := fun he => (A.across_independent H hg).ne_zero 1 (congrArg Subtype.val he)
  have hn := eigen_read H.hn H.core H.hf H.J H.a H.y H.h H.f ha H.z.val H.hp
    H.A H.B H.hobs w hw r hA
  exact ⟨r,s,fun h => hn (by rw [hB,h,zero_smul]),hA,hB⟩

def Match (d : Alg21 K) (x Z w η : ProfileCol K) : Prop :=
  ∃ P Q R S : ProfileCol K, LinearIndependent K ![P,Q] ∧ LinearIndependent K ![R,S] ∧
    η ⬝ᵥ P = 0 ∧ η ⬝ᵥ Q = 0 ∧ η ⬝ᵥ R = 0 ∧ η ⬝ᵥ S = 0 ∧
    ∀ j, d.V j *ᵥ x ≠ 0 → w ⬝ᵥ (d.U j *ᵥ η) ≠ 0 →
      ∃ r : K, r ≠ 0 ∧ R ⬝ᵥ (d.V j *ᵥ Z) = r * (P ⬝ᵥ (d.V j *ᵥ x)) ∧
        S ⬝ᵥ (d.V j *ᵥ Z) = r * (Q ⬝ᵥ (d.V j *ᵥ x))

theorem pair_ind (h f : ProfileCol K) (hi : LinearIndependent K ![h,f]) (l r s : K)
    (hs : s ≠ 0) :
    let g := h + l • f
    LinearIndependent K ![g,(-s⁻¹) • (f + r • g)] := by
  intro g
  apply LinearIndependent.pair_iff.mpr
  intro u v hv
  let w := v * (-s⁻¹)
  have he : (u+w*r) • h + ((u+w*r)*l+w) • f = 0 := by
    unfold w
    unfold g at hv
    rw [← hv]
    module
  obtain ⟨h1,h2⟩ := LinearIndependent.pair_iff.mp hi _ _ he
  rw [h1,zero_mul,zero_add] at h2
  rw [h2,zero_mul,add_zero] at h1
  exact ⟨h1,(mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr (inv_ne_zero hs))⟩

#print axioms effective
#print axioms eigen_pair
#print axioms pair_ind
end Axes
end R21.Solo
