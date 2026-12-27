import R21.CKoszul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K]

def faces : Fin 10 → Fin 10 × Fin 10 × Fin 10 :=
  ![(4,1,0),(5,2,0),(6,3,0),(7,2,1),(8,3,1),
    (9,3,2),(7,5,4),(8,6,4),(9,6,5),(9,8,7)]

theorem faces_ok : ∀ i : Fin 10,
    pairs (faces i).1 = ((triples i).2.1,(triples i).2.2) ∧
    pairs (faces i).2.1 = ((triples i).1,(triples i).2.2) ∧
    pairs (faces i).2.2 = ((triples i).1,(triples i).2.1) := by decide

theorem pairs_cover : ∀ a b : Fin 5, a ≠ b →
    ∃ i : Fin 10, pairs i = (a,b) ∨ pairs i = (b,a) := by decide

def wedgeOne (f : Fin 5 → K) : (Fin 5 → K) →ₗ[K] (Fin 10 → K) where
  toFun v i := f (pairs i).1 * v (pairs i).2 - f (pairs i).2 * v (pairs i).1
  map_add' := by intro v w; funext i; simp only [Pi.add_apply]; ring
  map_smul' := by intro a v; funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

def wedgeTwo (f : Fin 5 → K) : (Fin 10 → K) →ₗ[K] (Fin 10 → K) where
  toFun v i := f (triples i).1 * v (faces i).1 - f (triples i).2.1 * v (faces i).2.1 +
    f (triples i).2.2 * v (faces i).2.2
  map_add' := by intro v w; funext i; simp only [Pi.add_apply]; ring
  map_smul' := by intro a v; funext i; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem wedgeOne_ker (f : Fin 5 → K) (hf : f ≠ 0) :
    (wedgeOne f).ker ≤ K ∙ f := by
  intro v hv
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hf
  change f a ≠ 0 at ha
  change wedgeOne f v = 0 at hv
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(f a)⁻¹ * v a, ?_⟩
  funext b
  have h : f a * v b = f b * v a := by
    by_cases hab : a = b
    · rw [hab]
    obtain ⟨i,hi⟩ := pairs_cover a b hab
    have e := congrFun hv i
    change f (pairs i).1 * v (pairs i).2 - f (pairs i).2 * v (pairs i).1 = 0 at e
    rcases hi with h1 | h2
    · rw [h1] at e
      exact sub_eq_zero.mp e
    · rw [h2] at e
      exact (sub_eq_zero.mp e).symm
  change (f a)⁻¹ * v a * f b = v b
  rw [mul_assoc, mul_comm (v a), ← h, inv_mul_cancel_left₀ ha]

theorem wedge_consecutive (f : Fin 5 → K) :
    (wedgeOne f).range ≤ (wedgeTwo f).ker := by
  rintro _ ⟨v,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  obtain ⟨h1,h2,h3⟩ := faces_ok i
  simp only [wedgeOne, wedgeTwo, LinearMap.coe_mk, AddHom.coe_mk, h1,h2,h3, Pi.zero_apply]
  ring

theorem wedgeTwo_bound (f : Fin 5 → K) : finrank K (wedgeTwo f).range ≤ 6 := by
  by_cases hf : f = 0
  · have hz : wedgeTwo f = 0 := by
      subst f
      ext v i
      simp [wedgeTwo]
    rw [hz, LinearMap.range_zero, finrank_bot]
    decide
  have hk := Submodule.finrank_mono (wedgeOne_ker f hf)
  rw [finrank_span_singleton hf] at hk
  have hi := Submodule.finrank_mono (wedge_consecutive f)
  have h1 := (wedgeOne f).finrank_range_add_finrank_ker
  have h2 := (wedgeTwo f).finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
  omega

end R21
