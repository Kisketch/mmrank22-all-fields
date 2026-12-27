import R21.D0Square

set_option autoImplicit false
open Module

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

/-- A pencil member nonzero throughout the joint support bounds the
dimension of the restriction of a four-dimensional word space. -/
def pencilWord05 (K : Type*) [Field K] {I : Type*} (s : Set I) : (I → K) →ₗ[K] (s → K) where
  toFun w i := w i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pencil_restrict_finrank_le_two
    (u v : J → K) (D V : Submodule K (J → K))
    (hd : finrank K D = 4) (hv : finrank K V = 3)
    (h1 : (1 : J → K) ∈ V)
    (hmu : ∀ w ∈ D, u * w ∈ V) (hmv : ∀ w ∈ D, v * w ∈ V)
    (hfull : ∃ a b : K, ∀ i : J,
      (a • u + b • v) i ≠ 0 ↔ u i ≠ 0 ∨ v i ≠ 0) :
    finrank K (D.map (pencilWord05 K {i | u i ≠ 0 ∨ v i ≠ 0})) ≤ 2 := by
  classical
  let S : Set J := {i | u i ≠ 0 ∨ v i ≠ 0}
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨a, b, hab⟩ := hfull
  let z : J → K := a • u + b • v
  have hz (i : J) : z i ≠ 0 ↔ i ∈ S := hab i
  let m := LinearMap.mulLeft K z
  let r := pencilWord05 K S
  have hle : D.map m ≤ V := by
    rintro _ ⟨w, hw, rfl⟩
    change z * w ∈ V
    have hproduct : z * w = a • (u * w) + b • (v * w) := by
      funext i
      simp only [z, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hproduct]
    exact V.add_mem (V.smul_mem a (hmu w hw)) (V.smul_mem b (hmv w hw))
  have hrankM := (m.domRestrict D).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hrankM
  have hne : D.map m ≠ V := by
    intro heq
    have hone : (1 : J → K) ∈ D.map m := heq.symm ▸ h1
    rcases hone with ⟨w, _, hw⟩
    have hnonzero (i : J) : z i ≠ 0 := by
      intro hi
      have hwi : z i * w i = 1 := congrFun hw i
      rw [hi, zero_mul] at hwi
      exact zero_ne_one hwi
    have hinj : Function.Injective (m.domRestrict D) := by
      intro w₁ w₂ he
      apply Subtype.ext
      funext i
      have hi : z i * w₁.val i = z i * w₂.val i := congrFun he i
      exact mul_left_cancel₀ (hnonzero i) hi
    have hker : (m.domRestrict D).ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have h := hrankM
    rw [heq, hker, finrank_bot, hv, hd] at h
    omega
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hsame : (m.domRestrict D).ker = (r.domRestrict D).ker := by
    ext w
    change (m.domRestrict D) w = 0 ↔ (r.domRestrict D) w = 0
    constructor
    · intro hw
      funext i
      change w.val i = 0
      have hi : z i * w.val i = 0 := congrFun hw i.val
      exact (mul_eq_zero.mp hi).resolve_left ((hz i.val).mpr i.property)
    · intro hw
      funext i
      change z i * w.val i = 0
      by_cases hi : i ∈ S
      · have hwi : w.val i = 0 := congrFun hw ⟨i, hi⟩
        rw [hwi, mul_zero]
      · have hzi : z i = 0 := by
          by_contra hzi
          exact hi ((hz i).mp hzi)
        rw [hzi, zero_mul]
  have hrankR := (r.domRestrict D).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hrankR
  rw [hsame] at hrankM
  change finrank K (D.map r) ≤ 2
  omega

#print axioms pencil_restrict_finrank_le_two

end Kernel21.D0
