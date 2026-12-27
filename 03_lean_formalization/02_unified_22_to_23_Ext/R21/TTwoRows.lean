import R21.TKernelBasis
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def TwoRows (d : Alg21 K) (η x y h f : ProfileCol K) (lam : K) : Prop :=
  ∃ z q : ProfileCol K, y ⬝ᵥ z = 0 ∧ y ⬝ᵥ q = 0 ∧ LinearIndependent K ![q,z] ∧
    ∀ i, ((h + lam • f) ⬝ᵥ (d.V i *ᵥ x)) * (q ⬝ᵥ (d.U i *ᵥ η)) +
      (f ⬝ᵥ (d.V i *ᵥ x)) * (z ⬝ᵥ (d.U i *ᵥ η)) = 0

theorem two_rows (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hc : c.F = coordinateHyperplane η)
    (J : (Mat K)ˣ) (a y h f l : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (ζ : Fin 21 → K) (hp : PairEq d η J a y h f ζ)
    (A B : Module.End K (PlaneV y))
    (hobs : ∀ z, OneRead d η J a h f z.val (A z).val (B z).val)
    (hl : l ≠ 0) (hyl : y ⬝ᵥ l = 0)
    (hB : ∀ v, ∃ q : K, (B v).val = q • l) :
    TwoRows d η (J.val *ᵥ a) y h f (y ⬝ᵥ a) := by
  obtain ⟨z,hz,hi⟩ := kernel_basis hn c hc J a y h f l ha hy ζ hp A B hobs hl hyl hB
  refine ⟨z.val,(A z).val,z.property,(A z).property,hi,?_⟩
  intro i
  have hv := hobs z i
  rw [hz,Submodule.coe_zero,mulVec_zero,mulVec_zero,dotProduct_zero,add_zero] at hv
  have h1 := hp.2.2.2 i a
  have h2 := hp.2.2.2 i (A z).val
  rw [show y ⬝ᵥ (A z).val = 0 from (A z).property,zero_mul,add_zero] at h2
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination hv + ((A z).val ⬝ᵥ (d.U i *ᵥ η)) * h1 -
    (a ⬝ᵥ (d.U i *ᵥ η)) * h2

theorem rows_raw (u : Fin 21 → Kˣ) (x y h f : ProfileCol K) (lam : K)
    (hp : TwoRows (d.rescale u) η x y h f lam) : TwoRows d η x y h f lam := by
  obtain ⟨z,q,h1,h2,h3,h4⟩ := hp
  refine ⟨z,q,h1,h2,h3,?_⟩
  intro i
  have hh := h4 i
  simp only [rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,dotProduct_smul,smul_eq_mul] at hh
  apply mul_left_cancel₀ (Units.ne_zero ((u i)⁻¹))
  rw [mul_zero]
  linear_combination hh

#print axioms two_rows
#print axioms rows_raw
end R21.Pole
