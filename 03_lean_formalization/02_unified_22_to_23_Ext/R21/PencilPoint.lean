import R21.PencilAxis
set_option autoImplicit false
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem pencil_point [IsAlgClosed K] (d : Alg21 K)
    (η : ProfileCol K) (hn : η ≠ 0) (u : Fin 21 → Kˣ)
    (c : (d.rescale u).NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hj : J.val ∈ pencil (d.rescale u) η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil (d.rescale u) η) :
    ∃ p s, Test d p s ∧ ∀ i ∈ labels d p s, a ⬝ᵥ ((d.rescale u).U i *ᵥ η) = 0 := by
  have hform := axis_of_pencil _ η hn J a y hy hj hr
  have hd : (profile (d.rescale u) η).1 = 2 := by rw [profile_preserved,ht]
  obtain ⟨hm,hm0,w,hw,hw0,hzero⟩ := axis_zero _ η hn J a y ha hy hform hd
  let m := (d.rescale u).toCoefficients.alpha (hyperplaneInput η a).val
  have hmc : m ∈ (d.rescale u).toCoefficients.alphaOn c.F := hf.symm ▸ hm
  have hwc : w ∈ conductor (d.rescale u).toCoefficients.gamma.range
      ((d.rescale u).toCoefficients.alphaOn c.F) := hf.symm ▸ hw
  obtain ⟨_,p,s,hp,hlabels⟩ := point_241 d η hn u c hf ht w hwc hw0 m hmc hm0 hzero
  refine ⟨p,s,hp,?_⟩
  intro i hi
  rw [hlabels] at hi
  have hz : m i = 0 := (mul_eq_zero.mp (show m i * w i = 0 from congrFun hzero i)).resolve_right hi
  simpa only [m,Coefficients.alpha_hyperplaneInput_apply,dotProduct_comm] using hz

#print axioms pencil_point
end R21.Pure
