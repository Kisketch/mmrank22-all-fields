import R21.GDFraction
import R21.GDLeading

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

noncomputable abbrev wt (X : Mat K) (m : Fin 21) := b.u m * trace (d.W m * X)
noncomputable abbrev prod (η : ProfileCol K) := ∏ m, b.den m η

theorem moment (X : Mat K) (η w v : ProfileCol K) :
    ∑ m, (v ⬝ᵥ C.V m) * trace (d.W m * X) * (w ⬝ᵥ (d.U m *ᵥ η)) =
      (v ⬝ᵥ η) * (w ⬝ᵥ (X *ᵥ C.x)) := by
  have he := d.trace_identity (vecMulVec η w) (vecMulVec C.x v) X
  rw [Matrix.mul_assoc,vecMulVec_mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,dotProduct_comm _ w] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ w,dotProduct_comm _ v]
  unfold V
  ring

theorem moment_p (X : Mat K) :
    ∑ m, b.wt X m * C.E m c.first = 0 := by
  have hh := moment (C := C) X c.first A.l b.β
  rw [b.hβ,zero_mul] at hh
  exact hh

theorem scaled (h : b.Good η) (X : Mat K) (hx : A.s ⬝ᵥ (X *ᵥ C.x) = 0) :
    b.slope η * packet (b.wt X) b.den b.num C.E η =
      ((b.β ⬝ᵥ η) * (A.L η * (A.g ⬝ᵥ (X *ᵥ C.x)))) * b.prod η := by
  have he := moment (C := C) X η (A.B η) b.β
  unfold B at he
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,hx,smul_zero,sub_zero,smul_eq_mul] at he
  rw [← he,packet,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  have hh := b.frac h m
  conv => rhs;rhs;unfold prod;rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  change b.slope η * (b.wt X m * b.num m η * C.E m η * _) = b.wt X m * C.M m η * _
  unfold wt
  linear_combination -(trace (d.W m * X)) * (∏ j ∈ Finset.univ.erase m, b.den j η) * hh

theorem remove_prod (X : Mat K)
    (h : ∑ m, b.wt X m * b.z m * C.E m c.first *
      ∏ j ∈ Finset.univ.erase m, b.den j (C.V A.r) = 0) :
    ∑ m, (if b.z m = 0 then 0 else b.wt X m * C.E m c.first) = 0 := by
  have hn : b.prod (C.V A.r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun m _ => (b.at_r m).1)
  apply mul_right_cancel₀ hn
  rw [Finset.sum_mul,zero_mul]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro m _
  by_cases hz : b.z m = 0
  · simp [hz]
  rw [if_neg hz,prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ m),(b.at_r m).2 hz]
  ring

end Axes
end Chart
end Coords
end R21.GD

