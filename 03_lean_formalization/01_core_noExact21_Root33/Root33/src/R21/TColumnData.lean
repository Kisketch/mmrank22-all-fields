import R21.TTwoRows
import R21.TOffLabel
import R21.TScaledPair
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem reading_nonzero (hn : η ≠ 0) (hg : W72Generic d η) (c : PhysicalAtom d.rotate)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hpair : PairEq d η J a y h f ζ) (h0 : h ⬝ᵥ c.first = 0)
    (i : Fin 21) (hi : i ∈ c.support) (hread : d.V i *ᵥ (J.val *ᵥ a) ≠ 0) :
    f ⬝ᵥ c.first ≠ 0 := by
  obtain ⟨v,hv⟩ := c.U_mem hi
  change vecMulVec c.first v = d.V i at hv
  intro hf
  let x := J.val *ᵥ a
  have hfx : f ⬝ᵥ (d.V i *ᵥ x) = 0 := by
    rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hf,smul_zero]
  have hh : h ⬝ᵥ (d.V i *ᵥ x) = 0 := by
    rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,h0,smul_zero]
  rw [dotProduct_comm] at hfx hh
  obtain ⟨k,hk⟩ := two_q_annihilators_detect_line η h f (d.V i *ᵥ x)
    hn hpair.1 hpair.2.1 hpair.2.2.1 hh hfx
  have hk0 : k ≠ 0 := by intro he;rw [he,zero_smul] at hk;exact hread hk
  apply avoid_single d η hg i c.first
  · intro w
    rw [← hv,vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hm : k • η ∈ (d.V i).mulVecLin.range := ⟨x,hk⟩
  simpa only [inv_smul_smul₀ hk0] using (d.V i).mulVecLin.range.smul_mem k⁻¹ hm

def ColumnData (d : Alg21 K) (η x T l : ProfileCol K) (J : (Mat K)ˣ)
    (a y h f : ProfileCol K) : Prop :=
  (∀ z : PlaneV y, ∃ (p : PlaneV y) (q : K), OneRead d η J a h f z.val p.val (q • l) ∧
    J.val *ᵥ (q • l) ∈ Submodule.span K {T} ∧ x ∈ Submodule.span K {J.val *ᵥ a}) ∧
  ∃ (z p : PlaneV y) (q : K), q ≠ 0 ∧ OneRead d η J a h f z.val p.val (q • l)

theorem column_data (u : Fin 21 → Kˣ) (x T l : ProfileCol K) (J : (Mat K)ˣ)
    (a y h f : ProfileCol K) (A B : Module.End K (PlaneV y))
    (hB0 : B ≠ 0)
    (ho : ∀ z, OneRead (d.rescale u) η J a h f z.val (A z).val (B z).val)
    (hB : ∀ v, ∃ q : K, (B v).val = q • l)
    (hx : ∃ q : K, q ≠ 0 ∧ x = q • (J.val *ᵥ a))
    (hT : ∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • T) :
    ColumnData d η x T l J a y h f := by
  have hraw (z : PlaneV y) : OneRead d η J a h f z.val (A z).val (B z).val := by
    intro i
    have hh := ho z i
    simp only [rescale,Coefficients.rescale,Units.smul_def,smul_mulVec,dotProduct_smul,smul_eq_mul] at hh
    apply mul_left_cancel₀ (Units.ne_zero ((u i)⁻¹))
    rw [mul_zero]
    linear_combination hh
  constructor
  case right =>
    obtain ⟨z,hz⟩ : ∃ z, B z ≠ 0 := by
      by_contra! h
      exact hB0 (LinearMap.ext h)
    obtain ⟨q,hq⟩ := hB z
    refine ⟨z,A z,q,?_,by rw [← hq];exact hraw z⟩
    intro h0
    exact hz (Subtype.ext (by rw [hq,h0,zero_smul];rfl))
  intro z
  obtain ⟨q,hq⟩ := hB z
  obtain ⟨r,_,hr⟩ := hT
  obtain ⟨s,_,hs⟩ := hx
  refine ⟨A z,q,?_,?_,Submodule.mem_span_singleton.mpr ⟨s,hs.symm⟩⟩
  · rw [← hq];exact hraw z
  · rw [mulVec_smul,hr,smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

#print axioms reading_nonzero
#print axioms column_data
end R21.Pole
