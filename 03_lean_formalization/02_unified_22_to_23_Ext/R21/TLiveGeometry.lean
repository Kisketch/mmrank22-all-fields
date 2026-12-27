import R21.TLive
import R21.TLiveOrth
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem compress_at (hn : η ≠ 0) (hg : W72Generic d η) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (e : PhysicalAtom d.rotate.rotate)
    {j : Fin 21} (hj : j ∈ e.support) (hz : a ⬝ᵥ (d.U j *ᵥ η) = 0) :
    let m := d.U j *ᵥ η
    let n := m ᵥ* (↑(J⁻¹) : Mat K)
    n ⬝ᵥ e.first ≠ 0 ∧ n ⬝ᵥ (J.val *ᵥ a) = 0 ∧
    d.V j = vecMulVec ((n ⬝ᵥ e.first)⁻¹ • (d.V j *ᵥ e.first)) n := by
  intro m n
  have h1 := c.one_mem
  rw [hf] at h1
  obtain ⟨t,ht'⟩ := d.exists_normalizing_row η hn h1
  have hk := zero_read hn hg c hf ht J a y ha hy h j hz
  let v := d.V j *ᵥ (J.val *ᵥ t)
  have he (x) : d.V j *ᵥ x = (n ⬝ᵥ x) • v := by
    have he := axis_compress_read d η hg j J m t (ht' j) (by
      intro z h0
      rw [hk z h0]
      exact Submodule.zero_mem _) x
    unfold n
    rw [← dotProduct_mulVec,dotProduct_comm m]
    exact he
  have hv : d.V j *ᵥ e.first ≠ 0 := by
    intro h0
    apply hj
    change trace (d.V j * vecMulVec e.first e.last) = 0
    rw [mul_vecMulVec,trace_vecMulVec,h0,zero_dotProduct]
  have hne : n ⬝ᵥ e.first ≠ 0 := fun h0 => hv (by rw [he,h0,zero_smul])
  refine ⟨hne,?_,?_⟩
  · unfold n
    rw [← dotProduct_mulVec,mulVec_mulVec,Units.inv_mul,one_mulVec,dotProduct_comm]
    exact hz
  · rw [he,inv_smul_smul₀ hne]
    ext r s
    have hh := congrFun (he (Pi.single s 1)) r
    simpa [mulVec, dotProduct,Pi.single_apply,vecMulVec_apply,mul_comm] using hh

theorem live_geometry [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (hx : b.last ⬝ᵥ (J.val *ᵥ a) = 0)
    {k : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support) (i : Fin 21)
    (hiy : d.U i *ᵥ η ∈ Submodule.span K {y}) (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0) :
    ∃ (w : firstD d η) (j : Fin 21), w.val k = 0 ∧
      (∀ u, input d η u * w.val = 0 → u = 0) ∧
      j ∈ e.support ∧ j ≠ k ∧ w.val j ≠ 0 ∧
      let m := d.U j *ᵥ η
      let n := m ᵥ* (↑(J⁻¹) : Mat K)
      a ⬝ᵥ m = 0 ∧ n ⬝ᵥ e.first ≠ 0 ∧ n ⬝ᵥ (J.val *ᵥ a) = 0 ∧
      d.V j = vecMulVec ((n ⬝ᵥ e.first)⁻¹ • (d.V j *ᵥ e.first)) n := by
  have hb := common b c e hk he
  obtain ⟨w,hw,hfree⟩ := erase_common d η hn core hf ht b k hb
  obtain ⟨j,hj,hne,hwj⟩ := live hn core hf ht J a y ha hy h b e hx k hb he w hw hfree
  have h0 := (live_orthogonal hn J a y hy h c e hk he w hw i hiy hsi).2.2 j hj hwj
  exact ⟨w,j,hw,hfree,hj,hne,hwj,h0,compress_at hn hg core hf ht J a y ha hy h e hj h0⟩

#print axioms compress_at
#print axioms live_geometry
end R21.Pole
