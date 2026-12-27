import R21.TTwoRows
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem common_killer (x y h f : ProfileCol K) (lam : K) (hR : TwoRows d η x y h f lam)
    (i r : Fin 21) (c : K) (hc : c ≠ 0) (hi : d.V i *ᵥ x = c • (d.V r *ᵥ x))
    (hr : ¬ (h ⬝ᵥ (d.V r *ᵥ x) = 0 ∧ f ⬝ᵥ (d.V r *ᵥ x) = 0)) :
    ∃ u : ProfileCol K, u ≠ 0 ∧ y ⬝ᵥ u = 0 ∧
      u ⬝ᵥ (d.U i *ᵥ η) = 0 ∧ u ⬝ᵥ (d.U r *ᵥ η) = 0 := by
  obtain ⟨z,q,hz,hq,hli,hall⟩ := hR
  let a := (h + lam • f) ⬝ᵥ (d.V r *ᵥ x)
  let b := f ⬝ᵥ (d.V r *ᵥ x)
  refine ⟨a • q + b • z,?_,?_,?_,?_⟩
  · intro he
    obtain ⟨ha,hb⟩ := LinearIndependent.pair_iff.mp hli a b he
    apply hr
    unfold a at ha
    unfold b at hb
    rw [add_dotProduct,smul_dotProduct,hb,smul_zero,add_zero] at ha
    exact ⟨ha,hb⟩
  · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hq,hz,smul_zero,smul_zero,zero_add]
  · rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    apply mul_left_cancel₀ hc
    rw [mul_zero,mul_add,← mul_assoc,← mul_assoc]
    have hh := hall i
    rw [hi,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    exact hh
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  exact hall r

theorem project_ratio (y u l X R : ProfileCol K) (hy : y ≠ 0) (hu : u ≠ 0)
    (hyl : y ⬝ᵥ l = 0) (hyu : y ⬝ᵥ u = 0) (huX : u ⬝ᵥ X = 0) (huR : u ⬝ᵥ R = 0)
    (hlX : l ⬝ᵥ X ≠ 0) :
    ∀ w : ProfileCol K, y ⬝ᵥ w = 0 →
      (w ⬝ᵥ R) * (l ⬝ᵥ X) = (w ⬝ᵥ X) * (l ⬝ᵥ R) := by
  have hi : LinearIndependent K ![l,u] := by
    rw [linearIndependent_fin2]
    refine ⟨hu,?_⟩
    intro c hc
    change c • u = l at hc
    exact hlX (by rw [← hc,smul_dotProduct,huX,smul_zero])
  let v := (l ⬝ᵥ X) • R - (l ⬝ᵥ R) • X
  have h (b : ProfileCol K) : v ⬝ᵥ b = (l ⬝ᵥ X) * (b ⬝ᵥ R) - (l ⬝ᵥ R) * (b ⬝ᵥ X) := by
    unfold v
    rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  obtain ⟨k,hk⟩ := two_q_annihilators_detect_line y l u v hy hyl hyu hi
    (by rw [h,mul_comm,sub_self]) (by rw [h,huR,huX,mul_zero,mul_zero,sub_self])
  intro w hw
  have hh := h w
  rw [hk,smul_dotProduct,hw,smul_zero] at hh
  linear_combination -hh

#print axioms common_killer
#print axioms project_ratio
end R21.Pole
