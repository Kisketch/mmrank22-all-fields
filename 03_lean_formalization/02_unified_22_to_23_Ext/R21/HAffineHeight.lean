import R21.HBalanceHeight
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

theorem affine_height (ht : V.P η) (H : Data d c e ξ i η) (E : Relations A H)
    (a b : K) (hs : H.secondAxis = a • F.z + b • A.x) :
    ∃ x y : K, ∀ j, F.InMix j → heightValue (A := A) H j = x + y * param F j := by
  let L := heightValue (A := A) H
  rcases V.group_split with he|⟨j,k,hj,hk,hne,hg⟩
  · by_cases hm : ∃ j, F.InMix j
    · obtain ⟨j,hj⟩ := hm
      obtain ⟨P,Q,hP,hbal⟩ := V.balance_height ht H E a b hs
      let B := H.h ⬝ᵥ (a • F.correction j + b • c.first)
      have hb (m) (h : F.InMix m) : L m * B = P + Q * param F m := by
        unfold B L
        rw [← he m j h hj]
        exact hbal _ h
      by_cases h0 : B = 0
      · have hq : Q ≠ 0 := by
          intro hz
          have hh := hb j hj
          rw [h0,mul_zero,hz,zero_mul,add_zero] at hh
          exact hP hh.symm
        refine ⟨L j,0,?_⟩
        intro m hm
        have h1 := hb j hj
        have h2 := hb m hm
        rw [h0,mul_zero] at h1 h2
        have heq : param F m = param F j := mul_left_cancel₀ hq (add_left_cancel (h2.symm.trans h1))
        rw [zero_mul,add_zero]
        exact V.height_eq ht H _ _ hm hj (he _ _ hm hj) heq
      refine ⟨P/B,Q/B,?_⟩
      intro m hm
      rw [div_mul_eq_mul_div,← add_div,eq_div_iff h0]
      exact hb _ hm
    exact ⟨0,0,fun j hj => (hm ⟨j,hj⟩).elim⟩
  have hd : param F k - param F j ≠ 0 := sub_ne_zero.mpr
    (by rw [param_inv,param_inv,ne_eq,_root_.inv_inj];exact Ne.symm hne)
  let y := (L k - L j) / (param F k - param F j)
  refine ⟨L j - y*param F j,y,?_⟩
  intro m hm
  rcases hg m hm with ⟨hp,hc,_⟩|⟨hp,hc,_⟩
  · have hp' : param F m = param F j := by rw [param_inv,param_inv,hp]
    rw [hp',sub_add_cancel]
    exact V.height_eq ht H _ _ hm hj hc hp'
  have hp' : param F m = param F k := by rw [param_inv,param_inv,hp]
  rw [hp',V.height_eq ht H _ _ hm hk hc hp']
  change L k = _
  have he : y * (param F k - param F j) = L k - L j := div_mul_cancel₀ _ hd
  linear_combination -he

#print axioms affine_height
end Variation
end Plane
end Axes
end R21.Solo
