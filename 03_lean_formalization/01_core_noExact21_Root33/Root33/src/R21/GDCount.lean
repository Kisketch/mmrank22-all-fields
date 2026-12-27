import R21.GDPoles

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

variable [IsAlgClosed K]

theorem no_flat {m n : Fin 21}
    (hm : b.Mix m) (hn : b.Mix n) (he : b.param m ≠ b.param n) (s : K) (hs : s ≠ 0) :
    ¬ b.FlatSlope s := by
  intro hf
  obtain ⟨v,hv,h1,h2⟩ := misses A
  obtain ⟨a,ha⟩ := hf
  let R : Form K := s⁻¹ • (a • S (A := A) - A.N)
  have hR : b.IsSlope R := by
    intro p hp'
    obtain ⟨η,hη,ht,he'⟩ := ha p hp'
    refine ⟨η,hη,ht,?_⟩
    rw [show R = s⁻¹ • (a • S (A := A) - A.N) from rfl,LinearMap.smul_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,S,LinearMap.add_apply,
      ← he',add_sub_cancel_left,inv_mul_cancel_left₀ hs]
  obtain ⟨k,hk,heq⟩ := b.exact_secant hR hm hn he
  have h0 := heq v
  have hz : R v = 0 := by
    unfold R
    rw [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smul_apply,h1,h2,smul_zero,sub_zero,smul_zero]
  rw [h1,h2,hz,zero_smul,zero_smul,zero_smul,sub_zero,sub_zero] at h0
  exact smul_ne_zero hk hv h0.symm

theorem normalize_secant {P : Form K} (hp : b.IsSlope P) {m n : Fin 21}
    (hm : b.Mix m) (hn : b.Mix n) (he : b.param m ≠ b.param n)
    (t : ProfileCol K) (ht : S (A := A) t = 0) (ht' : A.N t = 1) :
    e.last ⬝ᵥ t ≠ 0 ∧ ∀ v, S (A := A) v = 0 →
      A.N v • b.B m n + P v • b.G m n =
        ((b.param m)⁻¹ - (b.param n)⁻¹) •
          ((-(e.last ⬝ᵥ b.w A.r)/(e.last ⬝ᵥ t)) • v) := by
  obtain ⟨κ,hκ,hall⟩ := b.exact_secant hp hm hn he
  obtain ⟨hG,hB⟩ := b.epsilon_diff hm hn he
  have he' := congrArg (fun v => e.last ⬝ᵥ v) (hall t)
  rw [ht,ht',zero_smul,one_smul,zero_sub,dotProduct_sub,dotProduct_neg,dotProduct_smul,
    dotProduct_smul,hG,smul_zero,sub_zero,smul_eq_mul] at he'
  have h0 : e.last ⬝ᵥ t ≠ 0 := right_ne_zero_of_mul (he' ▸ neg_ne_zero.mpr hB : κ * (e.last ⬝ᵥ t) ≠ 0)
  refine ⟨h0,?_⟩
  intro v hv
  have hu := hall v
  rw [hv,zero_smul,zero_sub,sub_eq_add_neg,← neg_add] at hu
  have hk : ((b.param m)⁻¹ - (b.param n)⁻¹) * (-(e.last ⬝ᵥ b.w A.r)/(e.last ⬝ᵥ t)) = -κ := by
    rw [← mul_div_assoc,div_eq_iff h0,neg_mul,← he',neg_neg]
    simp only [B,diff,dotProduct_sub,dotProduct_smul,b.epsilon hm,b.epsilon hn,smul_eq_mul]
    ring
  rw [smul_smul,hk,neg_smul,← hu,neg_neg]

theorem count_aux (x y z u v w a A B : K) (hxy : x ≠ y) (hxz : x ≠ z) (hB : B ≠ 0)
    (h1 : x*u - y*v + a*(u-v) = (x-y)*A)
    (h2 : x*u - z*w + a*(u-w) = (x-z)*A)
    (h3 : u-v = (x-y)*B) (h4 : u-w = (x-z)*B) : y = z := by
  have g1 : u + (y+a)*B = A := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination h1 - (y+a)*h3
  have g2 : u + (z+a)*B = A := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxz)
    linear_combination h2 - (z+a)*h4
  apply mul_right_cancel₀ hB
  linear_combination g1 - g2

end Axes
end Chart
end Coords
end R21.GD

