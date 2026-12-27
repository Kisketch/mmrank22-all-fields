import R21.NForced
import R21.ZSquareLift
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

namespace Fiber
variable (C : Fiber d η)

theorem cap3 : (axisSet d η C.y).ncard ≤ 3 := by
  rw [← Set.fintypeCard_eq_ncard];exact C.card_le

theorem cap2 (hi : LinearIndependent K C.image2) : (axisSet d η C.y).ncard ≤ 2 := by
  rw [← Set.fintypeCard_eq_ncard]
  simpa [Module.finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank

theorem lower_cost : 4 ≤ finrank K (pairWords d η C.u C.v) :=
  cost_four C.hn C.core C.hf C.ht C.J C.a C.y C.h C.f C.ζ C.ha C.hp C.u C.v C.hu C.hv

theorem exact_cost [IsAlgClosed K] : finrank K (pairWords d η C.u C.v) = 4 := by
  apply le_antisymm _ C.lower_cost
  by_cases h : LinearIndependent K C.image2
  · obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (axisSet d η C.y).ncard ≠ 0 from
      ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) C.size))
    have hv : d.V j ≠ 0 := by
      intro he
      apply C.hl.ne_zero j
      apply LinearMap.ext
      intro T
      rw [Coefficients.physicalContraction_apply,he,zero_mulVec]
      rfl
    exact (sharp_axis_count C.hn C.core C.hf C.ht C.J C.a C.y C.h C.f C.ζ C.ha C.hp C.hax
      C.u C.v C.hu C.hv C.hi C.hg j hj hv).trans (Nat.add_le_add_left (C.cap2 h) 2)
  exact (C.forced_count h).trans (Nat.add_le_add_left C.cap3 1)

theorem image_ind (hs : (axisSet d η C.y).ncard ≤ 2) : LinearIndependent K C.image2 := by
  by_contra h
  have he := C.lower_cost.trans (C.forced_count h)
  omega

theorem all_w [IsAlgClosed K] (j : Fin 21) (hj : j ∈ axisSet d η C.y) :
    d.W j ∈ fixedColumnSpace (Q := Fin 3) C.x := by
  obtain ⟨z,t,hz,he⟩ := axis_lift C.hn C.J C.a C.y C.h C.f C.ζ C.ha C.hp
  have hy : C.y ≠ 0 := fun h => C.ha (by rw [h,zero_dotProduct])
  have ha : C.a ≠ 0 := fun h => C.ha (by rw [h,dotProduct_zero])
  have hx : C.x ≠ 0 := fun h0 =>
    ha ((Matrix.mulVec_injective_iff_isUnit.mpr C.J.isUnit) (h0.trans (mulVec_zero _).symm))
  exact square_lift d η C.hn C.core C.hf C.ht z hz t C.x C.y hx hy he C.u C.v C.hu C.hv
    C.exact_cost.le j hj

theorem two_ind (hs : (axisSet d η C.y).ncard ≤ 2)
    (i j : Fin 21) (hne : i ≠ j) (hi : i ∈ axisSet d η C.y) (hj : j ∈ axisSet d η C.y) :
    LinearIndependent K ![d.V i *ᵥ C.x,d.V j *ᵥ C.x] := by
  let m : C.I := ⟨i,hi⟩
  let n : C.I := ⟨j,hj⟩
  have hli := C.image_ind hs
  have hin : Function.Injective (![m,n] : Fin 2 → C.I) := by
    have hmn : m ≠ n := fun h => hne (congrArg Subtype.val h)
    intro x y heq
    fin_cases x <;> fin_cases y <;> first | rfl | exact (hmn heq).elim | exact (hmn heq.symm).elim
  have hpair : LinearIndependent K ![C.image2 m,C.image2 n] := by
    rw [show ![C.image2 m,C.image2 n] = C.image2 ∘ ![m,n] by funext k;fin_cases k <;> rfl]
    exact hli.comp _ hin
  apply LinearIndependent.pair_iff.mpr
  intro r s h
  apply LinearIndependent.pair_iff.mp hpair r s
  have kill (w : ProfileCol K) : r * (w ⬝ᵥ C.col m) + s * (w ⬝ᵥ C.col n) = 0 := by
    rw [← smul_eq_mul,← smul_eq_mul,← dotProduct_smul,← dotProduct_smul,← dotProduct_add]
    change w ⬝ᵥ (r • (d.V i *ᵥ C.x) + s • (d.V j *ᵥ C.x)) = 0
    rw [h,dotProduct_zero]
  funext k
  fin_cases k
  · exact kill C.h
  exact kill C.f

#print axioms exact_cost
#print axioms all_w
#print axioms two_ind
end Fiber
end R21.Terminal
