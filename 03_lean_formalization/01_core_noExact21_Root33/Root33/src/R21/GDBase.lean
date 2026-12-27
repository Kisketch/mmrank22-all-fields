import R21.TDense

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K]

def DoubleAt (d : Alg21 K) (c : PhysicalAtom d.rotate) (ξ i j : Fin 21)
    (η : ProfileCol K) : Prop :=
  ∃ u J a y h f, StableInput d η u J a y h f ∧
    d.U ξ *ᵥ η ≠ 0 ∧ d.U ξ *ᵥ η ∈ Submodule.span K {y} ∧
    h ⬝ᵥ c.first ≠ 0 ∧
    d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧ d.V j *ᵥ (J.val *ᵥ a) ≠ 0

end R21.GD
