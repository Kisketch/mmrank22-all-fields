import R21.D4Split05
import R21.D333Scalar2
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem d4_action_scalar (D V R : Submodule K (J → K))
    (hs : D ⊔ V = R) (hm : ∀ d ∈ D, ∀ v ∈ V, d*v ∈ R)
    (A : D →ₗ[K] Vec K) (hr : 2 ≤ finrank K A.range)
    (hk : ∀ d : D, A d = 0 → d.val ∈ V)
    (he : ∀ d f k l : D, d.val * f.val - k.val * l.val ∈ R → ∀ t : Vec K,
      (t ⬝ᵥ A d)*(t ⬝ᵥ A f) = (t ⬝ᵥ A k)*(t ⬝ᵥ A l))
    (u : J → K) (hu : u ∈ V) :
    ∃ c : K, ∀ d ∈ D, (u - c • (1 : J → K))*d ∈ V := by
  obtain ⟨σ,hσ⟩ := d4Split05_exists_section D V R hs
  let z : D →ₗ[K] R := ((LinearMap.mulLeft K u).domRestrict D).codRestrict R
    (fun d => by change u * d.val ∈ R; rw [mul_comm]; exact hm _ d.property _ hu)
  let B := σ.comp z
  have hres (d f : D) :
      (B d).val * f.val - (B f).val * d.val ∈ R := by
    have h1 := d4Split05_mixed_residual σ hσ hm (z d) f
    have h2 := d4Split05_mixed_residual σ hσ hm (z f) d
    change (u * d.val)*f.val - (B d).val*f.val ∈ R at h1
    change (u * f.val)*d.val - (B f).val*d.val ∈ R at h2
    rw [mul_right_comm u f.val d.val] at h2
    simpa only [sub_sub_sub_cancel_left] using R.sub_mem h2 h1
  obtain ⟨c,hc⟩ := common_scalar A (A.comp B) hr
    (fun d f => he (B d) f (B f) d (hres d f))
  refine ⟨c,?_⟩
  intro d hd
  let w : D := ⟨d,hd⟩
  have h0 := hk (B w - c • w) (by rw [map_sub,map_smul];exact sub_eq_zero.mpr (hc w))
  have h1 := hσ (z w)
  change u*d - (B w).val ∈ V at h1
  change (B w).val - c • d ∈ V at h0
  rw [sub_mul,smul_mul_assoc,one_mul]
  simpa only [sub_add_sub_cancel] using V.add_mem h1 h0

#print axioms d4_action_scalar
end Kernel21.D0
