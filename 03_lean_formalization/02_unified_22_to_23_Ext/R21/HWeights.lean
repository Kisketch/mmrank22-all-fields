import R21.HDifference
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
theorem diag_row {j : Fin 21} (hj : j ∈ e.support) (n : ProfileCol K)
    (hw : d.W j = vecMulVec e.first n) (hk : d.U j *ᵥ η ≠ 0) :
    n ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := by
  obtain ⟨m,hm,hu⟩ := next_row (d := d.rotate) e j hj
  change d.U j = vecMulVec m e.last at hu
  have hne : d.W j * d.U j ≠ 0 := e.product_ne_zero hj
  have hn : n ⬝ᵥ m ≠ 0 := by
    intro h0
    apply hne
    rw [hw,hu,vecMulVec_mul_vecMulVec,h0,zero_smul,vecMulVec_zero]
  rw [hu,vecMulVec_mulVec,op_smul_eq_smul] at hk ⊢
  rw [dotProduct_smul,smul_eq_mul]
  exact mul_ne_zero (fun h => hk (by rw [h,zero_smul])) hn

theorem off_row {j k : Fin 21} (hj : j ∈ e.support) (hk : k ∈ e.support) (hne : j ≠ k)
    (n : ProfileCol K) (hw : d.W j = vecMulVec e.first n) :
    n ⬝ᵥ (d.U k *ᵥ η) = 0 := by
  have h0 := e.weighted_product ⟨k,hk⟩ ⟨j,hj⟩
  rw [if_neg (fun h => hne (congrArg Subtype.val h)),zero_smul] at h0
  have h : d.W j * d.U k = 0 := (smul_eq_zero.mp h0).resolve_left hk
  have h' : d.W j *ᵥ (d.U k *ᵥ η) = 0 := by rw [mulVec_mulVec,h,zero_mulVec]
  rw [hw,vecMulVec_mulVec,op_smul_eq_smul] at h'
  exact (smul_eq_zero.mp h').resolve_right e.first_ne_zero

namespace Data
variable (H : Data d c e ξ i η)

include H in
theorem column_nonzero (j : Fin 21) : d.U j *ᵥ η ≠ 0 := by
  have h1 := H.core.one_mem
  rw [H.hf] at h1
  obtain ⟨v,hv⟩ := (d.rescale H.u).exists_normalizing_row η H.hn h1
  intro h0
  have hh := hv j
  change v ⬝ᵥ (((↑((H.u j)⁻¹) : K) • d.U j) *ᵥ η) = 1 at hh
  rw [smul_mulVec,h0,smul_zero,dotProduct_zero] at hh
  exact zero_ne_one hh

include H in
theorem read_nontrivial {k j : Fin 21} (hk : k ∈ c.support) (hke : k ∈ e.support)
    (hj : j ∈ e.support) (hne : j ≠ k) (n : ProfileCol K) (hw : d.W j = vecMulVec e.first n)
    (hplane : (d.U ξ).mulVecLin.range = coordinateHyperplane c.last) :
    readForm (d.U ξ) n ≠ 0 := by
  have hm : d.U j *ᵥ η ∈ (d.U ξ).mulVecLin.range := by
    rw [hplane]
    exact high_read hk hke hj hne
  obtain ⟨v,hv⟩ := hm
  intro hz
  have hh := DFunLike.congr_fun hz v
  change n ⬝ᵥ (d.U ξ).mulVecLin v = 0 at hh
  rw [hv] at hh
  exact diag_row hj n hw (H.column_nonzero j) hh

include H in
theorem sweep_read {j k : Fin 21} (hj : j ∈ e.support) (hk : k ∈ e.support) (hne : j ≠ k)
    (n m : ProfileCol K) (hw : d.W j = vecMulVec e.first n) (hw' : d.W k = vecMulVec e.first m)
    (hm : m ⬝ᵥ (d.U ξ *ᵥ η) ≠ 0) :
    (readForm (d.U ξ) n η • m - readForm (d.U ξ) m η • n) ⬝ᵥ (d.U j *ᵥ η) ≠ 0 := by
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,off_row hk hj hne.symm m hw',
    smul_zero,zero_sub,neg_ne_zero,smul_eq_mul]
  exact mul_ne_zero hm (diag_row hj n hw (H.column_nonzero j))

#print axioms column_nonzero
#print axioms read_nontrivial
#print axioms sweep_read
end Data
end R21.Solo
