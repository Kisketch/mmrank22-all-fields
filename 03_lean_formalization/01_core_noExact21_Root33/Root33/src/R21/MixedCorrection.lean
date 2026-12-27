import R21.Chart
import R21.LiftPair
import R21.AxisRead

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

theorem outer_at {K : Type*} [Field K] (q s z : Vec K) :
    vecMulVec q s *ᵥ z = (s ⬝ᵥ z) • q := by
  funext i
  change (∑ k, (q i * s k) * z k) = (∑ k, s k * z k) * q i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mixed_correction {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (y₀ : Vec K) (hon : ∀ j : J, form c.x (U j) y₀ ≠ 0) (i : J)
    (R : Fin 2 → Fin 3 → Mat K) (Rstar Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K)
    (hexp : MixedExpansion U V W J c.e c.s R Rstar Vstar u v f)
    (hstar : Vstar *ᵥ c.z = 0)
    (C : Mat K) (hs : readout J U W c.x y₀ C ∈ supportedOn (stableGroup (alpha J U c.x y₀) i))
    (hz : C *ᵥ c.z = 0)
    (j l : Fin 2) (hjl : j ≠ l) (m : K) (hm : m ≠ 0)
    (hcoef : ∀ A : Mat K, ∀ y, (∀ b, A *ᵥ c.e b = if b = j then y else 0) →
        A *ᵥ (C *ᵥ c.t l) = m • y) :
    ∀ w : Vec K, ∃ (ξ : (axisEv U V J c.x y₀ i c.z).ker) (b : K),
      w = axisTest U V J c.x y₀ i c.z (c.t l) ξ + b • (Vstar *ᵥ c.t l) := by
  intro w
  let y := m⁻¹ • w
  obtain ⟨A,hA,hinside⟩ := hexp j y
  let M := A * C - inside U V W J A C
  have hmB : M ∈ axisBlock U V J c.x y₀ i :=
    localized_difference U V W h J c.x y₀ hon i C hs A
  have hout (z : Vec K) (hsz : c.s j ⬝ᵥ z = 0) :
      M *ᵥ z = A *ᵥ (C *ᵥ z) - (f j y * Matrix.trace (Rstar * C)) • (Vstar *ᵥ z) := by
    unfold M
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hinside,Matrix.add_mulVec,Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec,outer_at,hsz,zero_smul,smul_zero,Finset.sum_const_zero,zero_add]
  have hmem : (⟨M,hmB⟩ : axisBlock U V J c.x y₀ i) ∈ (axisEv U V J c.x y₀ i c.z).ker := by
    change M *ᵥ c.z = 0
    rw [hout _ (c.killed j),hz,hstar,Matrix.mulVec_zero,smul_zero,sub_zero]
  refine ⟨⟨⟨M,hmB⟩,hmem⟩,f j y * Matrix.trace (Rstar * C),?_⟩
  change w = M *ᵥ c.t l + _
  have hzero : c.s j ⬝ᵥ c.t l = 0 := by rw [c.right,ite_eq_right hjl]
  rw [hout _ hzero,sub_add_cancel,hcoef A y hA,show m • y = w from smul_inv_smul₀ hm w]

#print axioms mixed_correction
end R21.Outside
