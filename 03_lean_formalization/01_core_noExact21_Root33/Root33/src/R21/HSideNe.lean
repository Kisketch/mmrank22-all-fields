import R21.HCorrection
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

theorem side_ne (t) (ht : V.P t) : sideSlope A t ≠ 0 := by
  obtain ⟨_,hg,_,H,E,_,⟨a,b,_,_,hs⟩,_⟩ := V.valid t ht
  obtain ⟨r,_,hr⟩ := F.pick_rho
  have hh := F.trans_formula H hg a b r hr hs
  change A.transColumn H = a • (sideSlope A t • _ - _) at hh
  intro hz
  rw [hz,zero_smul,zero_sub,smul_neg,smul_comm] at hh
  unfold transColumn across at hh
  rw [mulVec_sub,mulVec_smul,show H.J.val *ᵥ c.last = H.secondAxis from rfl,hs] at hh
  have hcol : H.J.val *ᵥ A.side t = (A.slope t * b) • A.x := by
    rw [sub_eq_iff_eq_add.mp hh]
    module
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  have ht : A.side t = ((A.slope t*b)/q) • H.a := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr H.J.isUnit)
    rw [hcol,mulVec_smul,show H.J.val *ᵥ H.a = _ from hx,smul_smul,div_mul_cancel₀ _ hq]
  have hy := (A.side_pair H hg).2.1
  have hn : A.side t ≠ 0 := (A.side_pair H hg).2.2.1.ne_zero 1
  rw [ht,dotProduct_smul,smul_eq_mul] at hy
  exact hn (by rw [ht,(mul_eq_zero.mp hy).resolve_right H.ha,zero_smul])

theorem same_main (j k : Fin 21) (hj : F.InMix j) (hk : F.InMix k)
    (hs : F.signed F.z j = F.signed F.z k) (hc : F.correction j = F.correction k) :
    F.signed (F.mainColumn V.r) j = F.signed (F.mainColumn V.r) k := by
  let w := F.signed (F.mainColumn V.r) j - F.signed (F.mainColumn V.r) k
  have he : Submodule.span K {w} ≠ ⊤ := by
    by_cases hw : w = 0
    · rw [hw,Submodule.span_singleton_eq_bot.mpr rfl];exact bot_ne_top
    intro h
    have hh := finrank_span_singleton (K := K) hw
    rw [h,finrank_top,show finrank K (ProfileCol K) = 3 by simp [ProfileCol]] at hh
    omega
  obtain ⟨p,hp,h⟩ := perp_open _ he
  obtain ⟨t,ht,ht'⟩ := V.dense p hp
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp (V.diff t ht' j k hj hk)
  have hq' : q • t = sideSlope A t • w := by
    rw [hq]
    unfold motion w
    rw [hs,hc]
    module
  have h0 : q = 0 := by
    by_contra hn
    apply h t ht
    rw [← inv_smul_smul₀ hn t,hq']
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rw [h0,zero_smul] at hq'
  exact sub_eq_zero.mp ((smul_eq_zero.mp hq'.symm).resolve_left (V.side_ne t ht'))

#print axioms side_ne
#print axioms same_main
end Variation
end Plane
end Axes
end R21.Solo
