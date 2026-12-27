import R21.TPoleKernel
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

variable [Infinite K] {D : Form K}

theorem detect (v : ProfileCol K) (hv : v ≠ 0) :
    ∃ i, b.row i v ≠ 0 ∧ d.V i *ᵥ b.x ≠ 0 ∧ b.σ ⬝ᵥ (d.V i *ᵥ b.T) = 0 := by
  obtain ⟨g,_,hg,hT,_⟩ := two_independent_dual_rows _ _ b.hxt
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one v hv
  obtain ⟨q,hq⟩ := exists_dotProduct_eq_one b.l b.hl
  by_contra! hall
  have he : vecMulVec b.x u * vecMulVec v b.l =
      ∑ i, (trace (d.U i * vecMulVec v b.l) * trace (d.V i * vecMulVec b.x u)) • d.W i :=
    d.exact_formula _ _
  have hh := congrArg (fun M : Mat K => g ⬝ᵥ (M *ᵥ q)) he
  rw [vecMulVec_mul_vecMulVec,hu,one_smul,vecMulVec_mulVec,op_smul_eq_smul,
    dotProduct_comm b.l,hq,one_smul,hg,Matrix.sum_mulVec,dotProduct_sum] at hh
  apply one_ne_zero (hh.trans _)
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_vecMulVec,mul_vecMulVec,
    trace_vecMulVec,trace_vecMulVec,dotProduct_comm _ b.l]
  by_cases h0 : b.row i v = 0
  · rw [show b.l ⬝ᵥ (d.U i *ᵥ v) = 0 from h0,zero_mul,zero_mul]
  by_cases h1 : d.V i *ᵥ b.x = 0
  · rw [h1,zero_dotProduct,mul_zero,zero_mul]
  obtain ⟨t,ht⟩ := b.hout i (hall i h0 h1)
  rw [ht,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hT,smul_zero,mul_zero]

theorem parallel_label {E : Form K} (hD : S.IsPole D) (hE : S.IsPole E) (hne : D ≠ E)
    (hd : D (d.V b.r *ᵥ b.x) = 0) (he : E (d.V b.r *ᵥ b.x) = 0) :
    ∃ i, b.row i (d.V b.r *ᵥ b.x) ≠ 0 ∧ b.σ ⬝ᵥ (d.V i *ᵥ b.T) = 0 ∧
      ∃ q : K, q ≠ 0 ∧ d.V i *ᵥ b.x = q • (d.V b.r *ᵥ b.x) := by
  obtain ⟨i,hi,hi0,hs⟩ := detect (b := b) _ b.hv
  have zero (L : Form K) (hL : S.IsPole L) (h0 : L (d.V b.r *ᵥ b.x) = 0) :
      L (d.V i *ᵥ b.x) = 0 := by
    by_contra hz
    exact hi (by rw [S.active_row hL i hz,h0,mul_zero])
  obtain ⟨q,hq⟩ := shared_kernel b.p _ hD.1 hE.1 hne b.hv hd he _ (zero D hD hd) (zero E hE he)
  exact ⟨i,hi,hs,q,fun h => hi0 (by rw [hq,h,zero_smul]),hq⟩

#print axioms detect
#print axioms parallel_label
end Samples
end R21.Pole
