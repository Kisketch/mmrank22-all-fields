import StandardRankClaim
import R21.Final

set_option autoImplicit false
universe u

theorem rootMatchesStandard : ∀ (K : Type u) [Field K], StandardRankClaim K :=
  @noExact21

#print axioms rootMatchesStandard
set_option pp.all true in
#check @noExact21
set_option pp.all true in
#print rootMatchesStandard
