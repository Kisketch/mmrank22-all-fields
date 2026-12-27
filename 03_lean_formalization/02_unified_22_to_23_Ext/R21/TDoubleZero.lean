import R21.TPinExists
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure MvPolynomial
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem pins_transport (c : PhysicalAtom d.rotate) (i k : Fin 21) (η r a : ProfileCol K)
    (q : K) (hq : q ≠ 0) (hqa : a = q • r)
    (h : Pinned d c i k a η) : Pinned d c i k r η := by
  obtain ⟨u,J,b,y,l,f,z,hp,hl,⟨t,ht,he⟩,hne,hspan,hkill,h1,h2,h3,h4⟩ := h
  refine ⟨u,J,b,y,l,f,z,hp,hl,⟨t*q,mul_ne_zero ht hq,by rw [he,hqa,smul_smul]⟩,
    hne,hspan,hkill,h1,h2,?_,?_⟩
  · intro hz
    apply h3
    rw [hqa,smul_dotProduct,hz,smul_zero]
  · rw [hqa,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h4
    apply mul_left_cancel₀ hq
    linear_combination h4

theorem double_zero_low [IsAlgClosed K] (c : PhysicalAtom d.rotate) (i k : Fin 21)
    (hi : i ∈ c.support) (hk : k ∈ c.support) (hne : k ≠ i) (hr : (d.U k).rank ≤ 1)
    (hd : R21.Joint.Dense (DoubleZero c i)) : (d.U i).rank ≤ 1 := by
  let F := fun (G : Set (Fin 21)) (η : ProfileCol K) =>
    ∃ a, Defines c i k G a ∧ Pinned d c i k a η
  let S := poly (readForm (d.U i) c.last)
  have hS : S ≠ 0 := by
    intro hz
    have hh := congrArg (eval c.first) hz
    unfold S at hh
    rw [poly_eval,map_zero] at hh
    apply hi
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val i = 0
    rw [Coefficients.alpha_hyperplaneInput_apply]
    exact hh
  have hG : R21.Joint.Dense (fun t => ∃ G, F G t) := by
    intro p hp
    obtain ⟨η,hη,ht⟩ := hd (p*S) (mul_ne_zero hp hS)
    unfold OpenAt at hη
    rw [map_mul] at hη
    refine ⟨η,left_ne_zero_of_mul hη,pin_exists c i k hi hk hne hr η ht ?_⟩
    have hsi := right_ne_zero_of_mul hη
    unfold S at hsi
    rw [poly_eval] at hsi
    exact hsi
  obtain ⟨G,hg⟩ := dense_finite (P := F) hG
  obtain ⟨_,_,r,hr',_⟩ := hg 1 one_ne_zero
  apply pinned_low c i k hk hi hne r hr'.1 hr'.2.1
  intro p hp
  obtain ⟨η,hη,a,ha,hpin⟩ := hg p hp
  obtain ⟨q,hq⟩ := hr'.2.2.2 a ha.2.2.1
  have hq0 : q ≠ 0 := by
    intro h0
    exact ha.2.1 (by rw [hq,h0,zero_smul,zero_dotProduct])
  exact ⟨η,hη,pins_transport c i k η r a q hq0 hq hpin⟩

#print axioms pins_transport
#print axioms double_zero_low
end R21.Pole
