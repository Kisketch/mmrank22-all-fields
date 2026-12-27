import R21.TSecondLine
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem second_image (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (J : (Mat K)ˣ) (a y h f l : ProfileCol K) (hya : y ⬝ᵥ a ≠ 0)
    (hl : l ≠ 0) (hyl : y ⬝ᵥ l = 0)
    (hr : ∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • e.first)
    {k j : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (hj : j ∈ c.support) (hne : j ≠ k)
    (haj : a ⬝ᵥ (d.U j *ᵥ η) ≠ 0)
    (hjx : d.V j *ᵥ (J.val *ᵥ a) = 0)
    (ζ : Fin 21 → K) (hp : PairEq d η J a y h f ζ) (h0 : h ⬝ᵥ c.first = 0)
    (A B : Module.End K (PlaneV y))
    (ho : ∀ z, OneRead d η J a h f z.val (A z).val (B z).val)
    (z : PlaneV y) : ∃ q : K, (B z).val = q • l := by
  obtain ⟨r,_,hr⟩ := hr
  apply second_line c hj J a y l hya hl hyl hjx
    (by rw [hr,mulVec_smul,anchor_kills c e hk he hj hne,smul_zero]) _ (B z).property
  obtain ⟨v,hv⟩ := c.U_mem hj
  change vecMulVec c.first v = d.V j at hv
  have kill (x) : h ⬝ᵥ (d.V j *ᵥ x) = 0 := by
    rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,h0,smul_zero]
  have hh := ho z j
  rw [kill,zero_add,hjx,dotProduct_zero,mul_zero,add_zero] at hh
  let x := J.val *ᵥ (B z).val
  have hf0 : f ⬝ᵥ (d.V j *ᵥ x) = 0 := (mul_eq_zero.mp hh).resolve_left haj
  obtain ⟨q,hq⟩ := two_q_annihilators_detect_line η h f (d.V j *ᵥ x)
    hn hp.1 hp.2.1 hp.2.2.1 (by rw [dotProduct_comm,kill]) (by rw [dotProduct_comm,hf0])
  by_cases hq0 : q = 0
  · rw [hq0,zero_smul] at hq;exact hq
  exfalso
  apply avoid_single d η hg j c.first
  · intro w
    rw [← hv,vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hm : q • η ∈ (d.V j).mulVecLin.range := ⟨x,hq⟩
  simpa only [inv_smul_smul₀ hq0] using (d.V j).mulVecLin.range.smul_mem q⁻¹ hm

#print axioms second_image
end R21.Pole
