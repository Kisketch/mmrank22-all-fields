import R21.TLivePair
import R21.TReadSingle
import R21.TRowPreimage
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem row_aligned (hn : η ≠ 0) (hg : W72Generic d η) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hya : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y) (b : PhysicalAtom d)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate) (hp : a ⬝ᵥ b.first = 0)
    {k i j : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    (hiy : d.U i *ᵥ η ∈ Submodule.span K {y}) (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0)
    (hvi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0)
    (hW : ∃ r : K, r ≠ 0 ∧ d.W i = vecMulVec (r • (J.val *ᵥ a)) c.last)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (l : ProfileCol K) (hl : l ≠ 0) (hs : c.last ᵥ* sliceMap d η w l = 0) :
    l ⬝ᵥ (d.U i *ᵥ η) = 0 ∧ l ⬝ᵥ (d.U j *ᵥ η) = 0 ∧ l ⬝ᵥ b.first ≠ 0 ∧
      ∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • e.first := by
  have hb := common b c e hk he
  obtain ⟨hwi,hwj,hli⟩ := live_pair hn core hf ht J a y ha hy hya h b c hp hk hb hi hj
    hik hjk hij hiy hsi hvi hW w hw hfree
  have hl1 := row_vanish c w l hs hi hwi
  have hl2 := row_vanish c w l hs hj hwj
  let t := (↑(J⁻¹) : Mat K) *ᵥ e.first
  have ht0 : t ≠ 0 := fun h0 => e.first_ne_zero ((Matrix.mulVec_injective_iff_isUnit.mpr
    (J⁻¹).isUnit) (h0.trans (mulVec_zero _).symm))
  have hh := row_preimage hn J a y h c e hk he w hw
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line t _ _ l ht0
    (row_vanish c w t hh hj hwj) (row_vanish c w t hh hi hwi) hli hl2 hl1
  have hr0 : r ≠ 0 := fun h0 => hl (by rw [hr,h0,zero_smul])
  have hjl : J.val *ᵥ l = r • e.first := by
    rw [hr,mulVec_smul]
    unfold t
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
  refine ⟨hl1,hl2,?_,r,hr0,hjl⟩
  intro hz
  obtain ⟨n,hn'⟩ := b.U_mem hb
  change vecMulVec b.first n = d.U k at hn'
  have h0 := zero_read hn hg core hf ht J a y ha hy h k
    (by rw [← hn',vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hp,smul_zero]) l
    (by rw [← hn',vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hz,smul_zero])
  rw [hjl,mulVec_smul] at h0
  have hZ := (smul_eq_zero.mp h0).resolve_left hr0
  apply he
  change trace (d.V k * vecMulVec e.first e.last) = 0
  rw [mul_vecMulVec,hZ,zero_vecMulVec,trace_zero]

#print axioms row_aligned
end R21.Pole
