import R21.HRayPair
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]


theorem ray_anchor : F.k ∈ e.support := by
  rcases F.hk with h|h
  · rw [h];exact A.hr
  rw [h];exact A.ht

theorem read_atom (l : Fin 21) :
    l ∈ e.support ↔ e.last ⬝ᵥ (d.V l *ᵥ e.first) ≠ 0 := by
  change trace (d.V l * vecMulVec e.first e.last) ≠ 0 ↔ _
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem anchor_diff (B : Basis (Fin 3) K (ProfileCol K)) (l : Fin 21) (hl : l ∉ e.support)
    (q r : K) (hq : q ≠ 0)
    (h0 : d.V l *ᵥ B 0 = q • (d.V F.k *ᵥ B 0))
    (h1 : d.V l *ᵥ B 1 = r • (d.V F.k *ᵥ B 1))
    (h2 : d.V l *ᵥ B 2 = q • (d.V F.k *ᵥ B 2)) :
    B.coord 1 e.first * (e.last ⬝ᵥ (d.V F.k *ᵥ B 1)) ≠ 0 ∧
      (r/q-1) * (B.coord 1 e.first * (e.last ⬝ᵥ (d.V F.k *ᵥ B 1))) =
        -(e.last ⬝ᵥ (d.V F.k *ᵥ e.first)) := by
  have hn := (read_atom F.k).mp F.ray_anchor
  have hz := not_ne_iff.mp (mt (read_atom l).mpr hl)
  have h : (r/q-1) * (B.coord 1 e.first * (e.last ⬝ᵥ (d.V F.k *ᵥ B 1))) =
      -(e.last ⬝ᵥ (d.V F.k *ᵥ e.first)) := by
    have ex (j : Fin 21) : e.last ⬝ᵥ (d.V j *ᵥ e.first) =
        B.coord 0 e.first * (e.last ⬝ᵥ (d.V j *ᵥ B 0)) +
        B.coord 1 e.first * (e.last ⬝ᵥ (d.V j *ᵥ B 1)) +
        B.coord 2 e.first * (e.last ⬝ᵥ (d.V j *ᵥ B 2)) := by
      conv => lhs; rw [expand_basis B e.first]
      simp only [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
    rw [ex,h0,h1,h2] at hz
    simp only [dotProduct_smul,smul_eq_mul] at hz
    rw [ex]
    field_simp
    linear_combination hz
  exact ⟨fun he => hn (by rw [he,mul_zero,eq_comm,neg_eq_zero] at h;exact h),h⟩

theorem anchor_ratio (B : Basis (Fin 3) K (ProfileCol K)) (l m : Fin 21)
    (hl : l ∉ e.support) (hm : m ∉ e.support)
    (q r u v : K) (hq : q ≠ 0) (hu : u ≠ 0)
    (h0 : d.V l *ᵥ B 0 = q • (d.V F.k *ᵥ B 0))
    (h1 : d.V l *ᵥ B 1 = r • (d.V F.k *ᵥ B 1))
    (h2 : d.V l *ᵥ B 2 = q • (d.V F.k *ᵥ B 2))
    (g0 : d.V m *ᵥ B 0 = u • (d.V F.k *ᵥ B 0))
    (g1 : d.V m *ᵥ B 1 = v • (d.V F.k *ᵥ B 1))
    (g2 : d.V m *ᵥ B 2 = u • (d.V F.k *ᵥ B 2)) : d.V l = (q/u) • d.V m := by
  obtain ⟨ha,hb⟩ := F.anchor_diff B l hl q r hq h0 h1 h2
  have hc := (F.anchor_diff B m hm u v hu g0 g1 g2).2
  have hv : r = q/u*v := by
    have hh := sub_left_inj.mp (mul_right_cancel₀ ha (hb.trans hc.symm))
    rw [div_eq_div_iff hq hu] at hh
    field_simp
    <;> linear_combination hh
  have he : (d.V l).mulVecLin = ((q/u) • d.V m).mulVecLin := by
    apply B.ext
    intro i'
    change d.V l *ᵥ B i' = ((q/u) • d.V m) *ᵥ B i'
    rw [smul_mulVec]
    fin_cases i'
    · change d.V l *ᵥ B 0 = (q/u) • (d.V m *ᵥ B 0); rw [h0,g0,smul_smul,div_mul_cancel₀ _ hu]
    · change d.V l *ᵥ B 1 = (q/u) • (d.V m *ᵥ B 1); rw [h1,g1,smul_smul,hv]
    change d.V l *ᵥ B 2 = (q/u) • (d.V m *ᵥ B 2); rw [h2,g2,smul_smul,div_mul_cancel₀ _ hu]
  ext a b
  have hh := congrFun (DFunLike.congr_fun he (Pi.single b 1)) a
  change (d.V l *ᵥ Pi.single b 1) a = (((q/u) • d.V m) *ᵥ Pi.single b 1) a at hh
  simpa [mulVec,dotProduct,Pi.single_apply] using hh

#print axioms anchor_diff
#print axioms anchor_ratio
end Plane
end Axes
end R21.Solo
