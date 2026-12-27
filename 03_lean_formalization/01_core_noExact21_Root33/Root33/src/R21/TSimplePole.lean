import R21.TSamples
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Family

noncomputable def direction (b : Family d) (i : Fin 21) : Form K :=
  (b.row i b.p)⁻¹ • b.row i

theorem horizontal (b : Family d) (D : Form K) (hD : D b.p = 1) :
    ∃ w : ProfileCol K, OnPlane D (poly (readForm b.Y w)) := by
  by_contra! hh
  have hle : b.Y.mulVecLin.range ≤ Submodule.span K {b.Y *ᵥ b.p} := by
    rintro _ ⟨v,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨D v,?_⟩
    funext i
    let w : ProfileCol K := Pi.single i 1
    obtain ⟨r,hr⟩ := proportional D (readForm b.Y w) b.p (by rw [hD];exact one_ne_zero) (hh w)
    have he := hr b.p
    rw [hD,mul_one] at he
    have hx : w ⬝ᵥ (b.Y *ᵥ v) = (w ⬝ᵥ (b.Y *ᵥ b.p)) * D v := by
      change readForm b.Y w v = readForm b.Y w b.p * D v
      rw [he];exact hr v
    change (D v • (b.Y *ᵥ b.p)) i = (b.Y *ᵥ v) i
    simpa [w,mul_comm] using hx.symm
  have h := Submodule.finrank_mono hle
  have hne : b.Y *ᵥ b.p ≠ 0 := fun he => b.hsy (by rw [he,dotProduct_zero])
  rw [Matrix.finrank_range_mulVecLin,b.hY,finrank_span_singleton hne] at h
  omega
end Family
namespace Samples
variable {b : Family d} (S : Samples b) {D : Form K} [Infinite K]

theorem away (hD : D b.p = 1) (w : ProfileCol K) (i : Fin 21)
    (hi : b.direction i ≠ D) : RegularAt S.P D (S.term w i) := by
  by_cases hp : b.row i b.p = 0
  · exact (RegularAt.const 0).congr (fun t _ => by simp [term,hp])
  have hB : OnPlane D (poly (b.row i)) := by
    by_contra hn
    obtain ⟨r,hr⟩ := proportional D (b.row i) b.p (by rw [hD];exact one_ne_zero) hn
    have he := hr b.p
    rw [hD,mul_one] at he
    apply hi
    apply LinearMap.ext
    intro v
    rw [Family.direction,LinearMap.smul_apply,smul_eq_mul,hr v,← he,inv_mul_cancel_left₀ hp]
  refine RegularAt.cancel _ hB ?_
  exact (((RegularAt.const (b.row i b.p)).mul
    ((RegularAt.lin (readForm (d.U i) w)).mul (RegularAt.lin (b.height i)))).mul
      (RegularAt.const (S.coeff i))).congr (fun t ht => (S.term_eq w i t ht).symm)

theorem on_direction (hD : D b.p = 1) (w : ProfileCol K) (i : Fin 21)
    (hi : b.direction i = D) (t : ProfileCol K) (ht : S.P t) :
    D t * S.term w i t =
      readForm (d.U i) w t * b.height i t * S.coeff i := by
  have hp : b.row i b.p ≠ 0 := by
    intro hz
    rw [← hi,Family.direction,hz,_root_.inv_zero,zero_smul,LinearMap.zero_apply] at hD
    exact zero_ne_one hD
  rw [← hi,Family.direction,LinearMap.smul_apply,smul_eq_mul,mul_assoc,S.term_eq w i t ht]
  change _ = (w ⬝ᵥ (d.U i *ᵥ t)) * b.height i t * S.coeff i
  rw [mul_assoc (b.row i b.p),inv_mul_cancel_left₀ hp]

theorem simple (hD : D b.p = 1) : RegularAt S.P D (fun t => D t * S.fp t) := by
  obtain ⟨w,hw⟩ := b.horizontal D hD
  apply RegularAt.cancel _ hw
  have hreg (i : Fin 21) : RegularAt S.P D (fun t => D t * S.term w i t) := by
    by_cases hi : b.direction i = D
    · exact (((RegularAt.lin (readForm (d.U i) w)).mul (RegularAt.lin (b.height i))).mul
        (RegularAt.const (S.coeff i))).congr (fun t ht => (S.on_direction hD w i hi t ht).symm)
    exact (RegularAt.lin D).mul (S.away hD w i hi)
  apply (RegularAt.sum Finset.univ (fun i t => D t * S.term w i t) (fun i _ => hreg i)).congr
  intro t ht
  rw [← Finset.mul_sum,← S.expansion t ht w,mul_left_comm]

#print axioms Family.horizontal
#print axioms away
#print axioms on_direction
#print axioms simple
end Samples
end R21.Pole
