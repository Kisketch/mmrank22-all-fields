import R21.TColumnData
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {x T l a y h f : ProfileCol K} {J : (Mat K)ˣ} {ζ : Fin 21 → K}

theorem col_eq (hp : PairEq d η J a y h f ζ)
    (z p : PlaneV y) (q : K) (ho : OneRead d η J a h f z.val p.val (q • l)) (i : Fin 21) :
    let v := d.V i *ᵥ (J.val *ᵥ a)
    let g := h + (y ⬝ᵥ a) • f
    (a ⬝ᵥ (d.U i *ᵥ η)) * (q * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ l)))) +
      (g ⬝ᵥ v) * (p.val ⬝ᵥ (d.U i *ᵥ η)) + (f ⬝ᵥ v) * (z.val ⬝ᵥ (d.U i *ᵥ η)) = 0 := by
  intro v g
  have hh := ho i
  rw [mulVec_smul,mulVec_smul,dotProduct_smul,smul_eq_mul] at hh
  have h1 := hp.2.2.2 i a
  have h2 := hp.2.2.2 i p.val
  rw [show y ⬝ᵥ p.val = 0 from p.property,zero_mul,add_zero] at h2
  unfold v g
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  linear_combination hh + (p.val ⬝ᵥ (d.U i *ᵥ η)) * h1 - (a ⬝ᵥ (d.U i *ᵥ η)) * h2

theorem active_nonzero (hp : PairEq d η J a y h f ζ)
    (hc : ColumnData d η x T l J a y h f) (hy : y ⬝ᵥ l = 0)
    (hT : ∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • T)
    (i : Fin 21) (hi : l ⬝ᵥ (d.U i *ᵥ η) ≠ 0)
    (hv : ¬ (h ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) = 0 ∧ f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) = 0)) :
    a ⬝ᵥ (d.U i *ᵥ η) ≠ 0 ∧ d.V i *ᵥ T ≠ 0 := by
  let z : PlaneV y := ⟨l,hy⟩
  obtain ⟨p,q,ho,_⟩ := hc.1 z
  have hh := col_eq hp z p q ho i
  have h1 := hp.2.2.2 i a
  let v := d.V i *ᵥ (J.val *ᵥ a)
  have hno (hg : (h + (y ⬝ᵥ a) • f) ⬝ᵥ v = 0)
      (he : (a ⬝ᵥ (d.U i *ᵥ η)) * (q * (f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ l)))) = 0) : False := by
    dsimp only at hh
    rw [he,hg,zero_mul,zero_add,zero_add] at hh
    have hf := (mul_eq_zero.mp hh).resolve_right hi
    rw [add_dotProduct,smul_dotProduct,hf,smul_zero,add_zero] at hg
    exact hv ⟨hg,hf⟩
  constructor
  · intro hz
    apply hno
    · unfold v
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul,h1,hz,zero_mul]
    rw [hz,zero_mul]
  intro hz
  obtain ⟨r,_,hr⟩ := hT
  have h0 : d.V i *ᵥ (J.val *ᵥ l) = 0 := by rw [hr,mulVec_smul,hz,smul_zero]
  have hl := hp.2.2.2 i l
  rw [h0,dotProduct_zero,hy,zero_mul,zero_add] at hl
  have hζ := (mul_eq_zero.mp hl.symm).resolve_left hi
  apply hno
  · unfold v
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,h1,hζ,mul_zero]
  rw [h0,dotProduct_zero,mul_zero,mul_zero]

#print axioms col_eq
#print axioms active_nonzero
end R21.Pole
