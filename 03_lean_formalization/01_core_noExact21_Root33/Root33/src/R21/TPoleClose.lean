import R21.TRatioObstruction
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} {S : Samples b}

variable [Infinite K] {D : Form K}

theorem sweep_ratio (hD : S.IsPole D) (i : Fin 21) (hi : InClass b D i)
    (u v : ProfileCol K) :
    ∃ F : Form K, ∀ t, sweep b u v t ⬝ᵥ (d.U i *ᵥ t) = b.row i t * F t := by
  obtain ⟨F,hF⟩ := S.linear_ratio hD i hi.1 hi.2 u v
  refine ⟨F,fun t => ?_⟩
  rw [sweep,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  exact hF t

theorem no_inactive (H : Inactive S) : False := by
  obtain ⟨u,v,i,j,k,hd,hi,hj,hk,hij⟩ := three_rays H
  have hli : H.L (ray b i) = 0 := by by_contra h;exact exclusive H hi.2 ⟨hi.1,h⟩
  have hlj : H.L (ray b j) = 0 := by by_contra h;exact exclusive H hj.2 ⟨hj.1,h⟩
  have hqk : H.Q (ray b k) = 0 := by by_contra h;exact exclusive H hk.2 ⟨h,hk.1⟩
  obtain ⟨B,h0,h1,h2⟩ := make_basis _ _ _ H.L hli hlj H.hl hij
  obtain ⟨F,hF⟩ := sweep_ratio H.hQ i hi u v
  obtain ⟨G,hG⟩ := sweep_ratio H.hQ j hj u v
  obtain ⟨A,hA⟩ := sweep_ratio H.hL k hk u v
  apply ratio_obstruction B (ray b k) H.Q H.L (by rw [h0];exact hi.1)
    (by rw [h1];exact hj.1) (by rw [h2];exact H.hq) hqk
    (by rw [h0];exact hli) (by rw [h1];exact hlj) hk.1 F G A hd
  intro t ht
  obtain ⟨_,hqt,hlt,hne,_,P,R,hp,hr,hpr,hr0,hn,he⟩ := ht
  have hx (l : Fin 21) (ha : b.row l ≠ 0) (f : Form K)
      (hf : ∀ t, sweep b u v t ⬝ᵥ (d.U l *ᵥ t) = b.row l t * f t) :
      P ⬝ᵥ ray b l + (R ⬝ᵥ ray b l)*f t = 0 := by
    have he' := he l
    rw [hf] at he'
    apply mul_left_cancel₀ (hne l ha)
    rw [mul_zero]
    linear_combination he'
  refine ⟨hqt,hlt,P,R,hp,hr,hpr,?_,?_,?_,?_,hx k hk.2 A hA⟩
  · rw [h2];exact hr0
  · rw [h0];exact hn i hi.1
  · rw [h0];exact hx i hi.2 F hF
  · rw [h1];exact hx j hj.2 G hG

theorem no_family (b : Family d) : False := by
  obtain ⟨S,h⟩ := inactive b
  obtain ⟨H⟩ := h
  exact no_inactive H

end Samples

theorem no_moving_single [Infinite K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (h : PlaneCase a p) (hd : d ∈ R21.Pure.orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i j k : Fin 21) (hk : ∀ b : PhysicalAtom d, k ∈ b.support)
    (hm : MovingPlane d c e p i j k) : False := by
  obtain ⟨b⟩ := family_of_moving hr h hd c e i j k hk hm
  exact Samples.no_family b

#print axioms Samples.no_inactive
#print axioms Samples.no_family
#print axioms no_moving_single
end R21.Pole
