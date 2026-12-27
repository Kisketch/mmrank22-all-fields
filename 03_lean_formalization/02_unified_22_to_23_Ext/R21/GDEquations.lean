import R21.TDense

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K]

def Eqs (d : Alg21 K) (η x : ProfileCol K) (J : (Mat K)ˣ)
    (f b₁ b₂ : ProfileCol K) : Prop :=
  ∃ D R D' R' : ProfileCol K,
    η ⬝ᵥ D = 0 ∧ η ⬝ᵥ R = 0 ∧ η ⬝ᵥ D' = 0 ∧ η ⬝ᵥ R' = 0 ∧
    LinearIndependent K ![D,R] ∧
    (∀ i, (D ⬝ᵥ (d.V i *ᵥ x)) * (b₁ ⬝ᵥ (d.U i *ᵥ η)) =
      (R ⬝ᵥ (d.V i *ᵥ x)) * (b₂ ⬝ᵥ (d.U i *ᵥ η))) ∧
    ∀ i, (b₁ ⬝ᵥ (d.U i *ᵥ η)) * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ b₂)) + D' ⬝ᵥ (d.V i *ᵥ x)) =
      (b₂ ⬝ᵥ (d.U i *ᵥ η)) * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ b₁)) + R' ⬝ᵥ (d.V i *ᵥ x))

end R21.GD
