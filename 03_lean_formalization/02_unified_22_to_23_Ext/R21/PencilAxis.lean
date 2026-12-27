import R21.AxisZero
import MMRank.ConductorJointSymmetry

set_option autoImplicit false
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

noncomputable def pencil (d : Alg21 K) (η : ProfileCol K) : Submodule K (Mat K) :=
  Submodule.span K (Set.range (jointSymmetrizerBlocks (d.hyperplaneSecondConductorFamily η)))

theorem pencil_symm (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (C : Mat K) (hc : C ∈ conductorPhysicalSpace d.toCoefficients.gamma
      (d.toCoefficients.alphaOn (coordinateHyperplane η))) :
    ∀ J ∈ pencil d η, (C * J).IsSymm := by
  have h : rowLinearEquiv C ∈ jointSymmetrizer (d.hyperplaneSecondConductorFamily η) :=
    d.conductorPhysicalSpace_le_jointSymmetrizer η hn ⟨C,hc,rfl⟩
  have hm := (mem_jointSymmetrizer_iff_blocks _ C).mp h
  intro J hJ
  induction hJ using Submodule.span_induction with
  | mem x hx => obtain ⟨z,rfl⟩ := hx;exact hm z
  | zero => simp [Matrix.IsSymm]
  | add A B _ _ hA hB => rw [Matrix.mul_add];exact hA.add hB
  | smul k A _ hA => rw [Matrix.mul_smul];exact hA.smul k

theorem axis_of_pencil (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0)
    (hj : J.val ∈ pencil d η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil d η) : AxisForm d η J a y := by
  intro C hC
  have hs := pencil_symm d η hn C hC
  refine ⟨hs _ hj,?_⟩
  have ht := hs _ hr
  rw [mul_vecMulVec, mulVec_mulVec] at ht
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
  refine Submodule.mem_span_singleton.mpr ⟨((C * J.val) *ᵥ a) i / y i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi]
  exact (ht.apply i j).symm

#print axioms pencil_symm
#print axioms axis_of_pencil
end R21.Pure
