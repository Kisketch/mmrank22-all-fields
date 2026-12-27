import R21.D0Exceptional
import R21.D0TwoFinal

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem odd_transfer (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I) :
    (p.ZX ∩ p.ZY).ncard = 1 ∨ (p.ZX ∩ p.ZY).ncard = 3 := by
  have h0 := p.zero_transfer len cap allY
  have h2 := p.two_transfer len cap allY
  have h4 := p.four_cross_transfer len cap allY
  have hh := (p.extend (algebraMap K (RatFunc K))).holes_le_four allY
  rw [← count_Y, p.lift_Y] at hh
  have hu := (Set.ncard_le_ncard (show p.ZX ∩ p.ZY ⊆ p.ZY from Set.inter_subset_right)
    (Set.toFinite _)).trans hh
  omega

end Kernel21.D0.Pair