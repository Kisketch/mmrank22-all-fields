import R21.D0Transfer
import Cap.WP1A_PlaneCapSevenComplete
set_option autoImplicit false
open Matrix Module MMRank
namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

theorem actual_W_planes (len : Fintype.card I = 21) (d : Alg K I) : WPlanes d := by
  intro P hP
  have h := (d.plane_card_le_seven_unconditional len).1 P hP
  exact ⟨h.2.2.2.2.2,h.2.2.2.2.1⟩

theorem actual_every_Y (len : Fintype.card I = 21) : EveryY K I :=
  allY_of_visible (fun d => (d.plane_card_le_seven_unconditional len).2) len

namespace Pair
variable {d : Alg K I} (p : Pair d)

theorem actual_ZY_bound (len : Fintype.card I = 21) : p.ZY.ncard ≤ 4 := by
  rw [p.count_Y]
  exact p.holes_le_four (actual_every_Y len)

theorem actual_ZX_bound (len : Fintype.card I = 21) : p.ZX.ncard ≤ 4 := by
  rw [← p.swap_Y]
  exact p.swap.actual_ZY_bound len

theorem actual_no_four (len : Fintype.card I = 21) : (p.ZX ∩ p.ZY).ncard ≠ 4 :=
  p.four_cross_transfer len (actual_W_planes len) (actual_every_Y len)

theorem actual_dark_bound (len : Fintype.card I = 21) : (p.ZX ∩ p.ZY).ncard ≤ 3 := by
  have hu := (Set.ncard_le_ncard (show p.ZX ∩ p.ZY ⊆ p.ZX from fun _ h => h.1)).trans
    (p.actual_ZX_bound len)
  have hn := p.actual_no_four len
  omega

theorem actual_four_kernel_lift (len : Fintype.card I = 21)
    (holes : p.ZY.ncard = 4) (dark2 : 2 ≤ (p.ZX ∩ p.ZY).ncard)
    (e : (p.extend (algebraMap K (RatFunc K))).Frame) :
    finrank (RatFunc K) ((p.extend (algebraMap K (RatFunc K))).onSet e p.ZY) = 1 :=
  p.four_kernel_lift len (actual_W_planes len) (actual_every_Y len) holes dark2 e

end Pair
#print axioms actual_W_planes
#print axioms actual_every_Y
#print axioms Pair.actual_ZY_bound
#print axioms Pair.actual_ZX_bound
#print axioms Pair.actual_no_four
#print axioms Pair.actual_dark_bound
#print axioms Pair.actual_four_kernel_lift
end Kernel21.D0
