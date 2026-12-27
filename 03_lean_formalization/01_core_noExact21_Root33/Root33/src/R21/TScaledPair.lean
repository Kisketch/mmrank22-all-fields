import R21.TLastLive
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def Scaled (d : Alg21 K) (η p x T l : ProfileCol K) (Y : Mat K) : Prop :=
  ∃ (L : Mat K) (F : ProfileCol K) (z : Fin 21 → K), L *ᵥ l = T ∧
    F ⬝ᵥ η = 0 ∧ F ⬝ᵥ p ≠ 0 ∧
    ∀ i u, (p ⨯₃ η) ⬝ᵥ (d.V i *ᵥ (L *ᵥ u)) +
      ((Y *ᵥ η) ⬝ᵥ u) * (F ⬝ᵥ (d.V i *ᵥ x)) = (u ⬝ᵥ (d.U i *ᵥ η)) * z i

theorem scale_pair (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hp : PairEq d η J a y h f ζ) (p x T l : ProfileCol K) (Y : Mat K)
    (h0 : h ⬝ᵥ p = 0) (hf : f ⬝ᵥ p ≠ 0) (hη : η ≠ 0)
    (hx : ∃ q : K, q ≠ 0 ∧ x = q • (J.val *ᵥ a))
    (hT : ∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • T)
    (hY : ∃ m : K, m ≠ 0 ∧ Y *ᵥ η = m • y) :
    Scaled d η p x T l Y := by
  obtain ⟨q,hq,hx⟩ := hx
  obtain ⟨r,hr,hT⟩ := hT
  obtain ⟨m,hm,hY⟩ := hY
  have hh : h ≠ 0 := hp.2.2.1.ne_zero 0
  obtain ⟨u,hu⟩ := cross_along p η h hh h0 ((dotProduct_comm _ _).trans hp.1)
  have hu0 : u ≠ 0 := by
    intro he
    rw [he,zero_smul] at hu
    apply crossProduct_ne_zero_iff_linearIndependent.mpr _ hu
    rw [linearIndependent_fin2]
    refine ⟨hη,?_⟩
    intro t ht
    change t • η = p at ht
    exact hf (by rw [← ht,dotProduct_smul,dotProduct_comm,hp.2.1,smul_zero])
  let s := (u * r⁻¹) / (m*q)
  have hs : s ≠ 0 := div_ne_zero (mul_ne_zero hu0 (inv_ne_zero hr)) (mul_ne_zero hm hq)
  have hsq : s * (m*q) = u*r⁻¹ := div_mul_cancel₀ _ (mul_ne_zero hm hq)
  refine ⟨r⁻¹ • J.val,s • f,fun i => u*r⁻¹*ζ i,?_,?_,?_,?_⟩
  · rw [smul_mulVec,hT,inv_smul_smul₀ hr]
  · rw [smul_dotProduct,dotProduct_comm f,hp.2.1,smul_zero]
  · rw [smul_dotProduct,smul_eq_mul];exact mul_ne_zero hs hf
  intro i v
  rw [hu,hY,hx,smul_mulVec,mulVec_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_dotProduct,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  linear_combination (u*r⁻¹) * (hp.2.2.2 i v) +
    ((y ⬝ᵥ v) * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)))) * hsq

#print axioms scale_pair
end R21.Pole
