import R21.HGroupSplit
import R21.HSideNe
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

theorem signed_x (j : Fin 21) (hj : F.InMix j) :
    F.signed A.x j = invParam F j • c.first + d.V F.k *ᵥ A.x := by
  rw [signed,F.mixed_expand j hj,smul_add,smul_smul,smul_smul,
    inv_mul_cancel₀ hj.2.2.1,one_smul,invParam,div_eq_mul_inv,mul_comm]

include V in
theorem signed_all (j k : Fin 21) (hj : F.InMix j) (hk : F.InMix k)
    (hc : F.correction j = F.correction k) (hp : invParam F j = invParam F k) :
    ∀ u, F.signed u j = F.signed u k := by
  have hz : F.signed F.z j = F.signed F.z k := by rw [signed_eq j hj,signed_eq k hk,hc,hp]
  have hx : F.signed A.x j = F.signed A.x k := by rw [signed_x j hj,signed_x k hk,hp]
  have hm := V.same_main j k hj hk hz hc
  let M := (F.Y (A.observed j))⁻¹ • d.V j - (F.Y (A.observed k))⁻¹ • d.V k
  have iff0 (u) : M *ᵥ u = 0 ↔ F.signed u j = F.signed u k := by
    unfold M signed
    rw [sub_mulVec,smul_mulVec,smul_mulVec,sub_eq_zero]
  have hz' := (iff0 F.z).mpr hz
  have hx' := (iff0 A.x).mpr hx
  have hm' := (iff0 _).mpr hm
  rw [mainColumn,mulVec_sub,hz',mulVec_smul,zero_sub,neg_eq_zero] at hm'
  have hT := (smul_eq_zero.mp hm').resolve_left V.hr
  obtain ⟨t,_,ht⟩ := V.dense 1 one_ne_zero
  obtain ⟨_,hg,_,H,_,_,⟨a,b,_,_,hs⟩,_⟩ := V.valid t ht
  obtain ⟨q,_,he⟩ := H.x_fixed A.x A.hx A.hW
  obtain ⟨B,h0,h1,h2⟩ := H.basis_S A.hk A.he A.hj A.hjk A.hji (hg.2.2.1 A.j A.hj)
  intro u
  apply (iff0 u).mp
  rw [expand_basis B u,h0,h1,h2,he,hs]
  simp only [mulVec_add,mulVec_smul,hx',hT,hz',smul_zero,zero_add]

include V in
theorem same_proportion (j k : Fin 21) (hj : F.InMix j) (hk : F.InMix k)
    (hc : F.correction j = F.correction k) (hp : invParam F j = invParam F k) :
    ∃ q : K, q ≠ 0 ∧ ∀ u, d.V j *ᵥ u = q • (d.V k *ᵥ u) := by
  refine ⟨F.Y (A.observed j) / F.Y (A.observed k),div_ne_zero hj.2.2.1 hk.2.2.1,?_⟩
  intro u
  have hh := V.signed_all j k hj hk hc hp u
  unfold signed at hh
  rw [div_eq_mul_inv,← smul_smul,← hh,smul_inv_smul₀ hj.2.2.1]

#print axioms signed_x
#print axioms signed_all
#print axioms same_proportion
end Variation
end Plane
end Axes
end R21.Solo
