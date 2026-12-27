import R21.TTwinFields
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} {S : Samples b}

variable [Infinite K] {D : Form K}

theorem find_read (b : Family d) (t w : ProfileCol K) (hw : w ≠ 0) (hD : D t ≠ 0) :
    ∃ i, D (d.V i *ᵥ b.x) ≠ 0 ∧ w ⬝ᵥ (d.U i *ᵥ t) ≠ 0 := by
  obtain ⟨g,hg⟩ := form_vector D
  have hx : b.x ≠ 0 := b.hxt.ne_zero 0
  by_contra! hh
  have hz : vecMulVec b.x g * vecMulVec t w = 0 := by
    rw [d.exact_formula]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
      dotProduct_comm _ w,dotProduct_comm _ g,← hg]
    by_cases hi : D (d.V i *ᵥ b.x) = 0
    · rw [hi,mul_zero,zero_smul]
    rw [hh i hi,zero_mul,zero_smul]
  rw [vecMulVec_mul_vecMulVec,← hg] at hz
  exact ((outerProduct_eq_zero_iff _ _).mp hz).elim hx (smul_ne_zero hD hw)

noncomputable abbrev ray (b : Family d) (i : Fin 21) := d.V i *ᵥ b.x

theorem exclusive (H : Inactive S) {i : Fin 21} (ha : b.row i ≠ 0) :
    ¬ (H.Q (ray b i) ≠ 0 ∧ H.L (ray b i) ≠ 0) := by
  rintro ⟨hq,hl⟩
  have hp : b.row i b.p ≠ 0 := by
    intro hz
    apply ha
    exact LinearMap.ext (fun t => by rw [S.active_row H.hQ i hq,hz,zero_mul];rfl)
  exact H.ne (LinearMap.ext fun t => mul_left_cancel₀ hp
    ((S.active_row H.hQ i hq t).symm.trans (S.active_row H.hL i hl t)))

def InClass (b : Family d) (D : Form K) (i : Fin 21) := D (ray b i) ≠ 0 ∧ b.row i ≠ 0

theorem one_class (hD : S.IsPole D) : ∃ i, InClass b D i := by
  obtain ⟨i,hi,hh⟩ := find_read b b.p b.l b.hl (show D b.p ≠ 0 by rw [hD.1];exact one_ne_zero)
  exact ⟨i,hi,fun he => hh (DFunLike.congr_fun he _)⟩

theorem two_in_class (H : Inactive S) {t w P R : ProfileCol K} (hQ : H.Q t ≠ 0)
    (hL : H.L t ≠ 0) (hi : LinearIndependent K ![b.l,w])
    (he : ∀ i, (P ⬝ᵥ ray b i) * b.row i t + (R ⬝ᵥ ray b i) * (w ⬝ᵥ (d.U i *ᵥ t)) = 0)
    (hn : ∀ i, H.Q (ray b i) ≠ 0 → R ⬝ᵥ ray b i ≠ 0) :
    ∃ i j, InClass b H.Q i ∧ InClass b H.Q j ∧ LinearIndependent K ![ray b i,ray b j] := by
  obtain ⟨j,hj⟩ := one_class H.hQ
  let r := -(P ⬝ᵥ ray b j) / (R ⬝ᵥ ray b j)
  have hw : w - r • b.l ≠ 0 := by
    intro hz
    have hh := LinearIndependent.pair_iff.mp hi (-r) 1 (by
      rw [one_smul,neg_smul,add_comm,← sub_eq_add_neg];exact hz)
    exact one_ne_zero hh.2
  obtain ⟨i,hq,hx⟩ := find_read b t _ hw hQ
  have hri := hn i hq
  have hx' : w ⬝ᵥ (d.U i *ᵥ t) ≠ r * b.row i t := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at hx
    exact sub_ne_zero.mp hx
  have ha : b.row i ≠ 0 := by
    intro hz
    have h0 := he i
    rw [hz,LinearMap.zero_apply,mul_zero,zero_add] at h0
    exact hx' (by rw [hz,LinearMap.zero_apply,mul_zero,(mul_eq_zero.mp h0).resolve_left hri])
  refine ⟨i,j,⟨hq,ha⟩,hj,?_⟩
  rw [linearIndependent_fin2]
  refine ⟨fun (h : ray b j = 0) => hj.1 (by rw [h,map_zero]),?_⟩
  intro a heq
  change a • ray b j = ray b i at heq
  have hrel : P ⬝ᵥ ray b i + (R ⬝ᵥ ray b i) * r = 0 := by
    rw [← heq,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
    unfold r
    rw [mul_div_cancel₀ _ (hn j hj.1),mul_neg,add_neg_cancel]
  apply hx'
  apply mul_left_cancel₀ hri
  linear_combination he i - (b.row i t) * hrel

#print axioms find_read
#print axioms exclusive
#print axioms two_in_class
end Samples
end R21.Pole
