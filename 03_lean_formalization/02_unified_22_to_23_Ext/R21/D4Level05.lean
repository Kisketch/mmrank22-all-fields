import R21.D4Res05

set_option autoImplicit false
open Module

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

/-- Restriction to the support of a multiplier has dimension at most two.
At dimension two, the product space meets each two-dimensional subspace of
the target in a nonzero word supported on the multiplier's support. -/
theorem level_restrict_finrank_le_two
    (u : J → K) (Q V Y : Submodule K (J → K))
    (hq : finrank K Q = 5) (hv : finrank K V = 3)
    (hy : finrank K Y = 2) (hyv : Y ≤ V)
    (h1 : (1 : J → K) ∈ V) (hmu : ∀ w ∈ Q, u * w ∈ V) :
    finrank K (Q.map (pencilWord05 K {i | u i ≠ 0})) ≤ 2 ∧
      (finrank K (Q.map (pencilWord05 K {i | u i ≠ 0})) = 2 →
        ∃ z ∈ Y, z ≠ 0 ∧ ∀ i ∉ ({i | u i ≠ 0} : Set J), z i = 0) := by
  classical
  let S : Set J := {i | u i ≠ 0}
  letI : Fintype S := Fintype.ofFinite S
  let m := LinearMap.mulLeft K u
  let r := pencilWord05 K S
  have hle : Q.map m ≤ V := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmu w hw
  have hrankM := (m.domRestrict Q).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hrankM
  have hne : Q.map m ≠ V := by
    intro heq
    have hone : (1 : J → K) ∈ Q.map m := heq.symm ▸ h1
    rcases hone with ⟨w, _, hw⟩
    have hnonzero (i : J) : u i ≠ 0 := by
      intro hi
      have hwi : u i * w i = 1 := congrFun hw i
      rw [hi, zero_mul] at hwi
      exact zero_ne_one hwi
    have hinj : Function.Injective (m.domRestrict Q) := by
      intro w₁ w₂ he
      apply Subtype.ext
      funext i
      have hi : u i * w₁.val i = u i * w₂.val i := congrFun he i
      exact mul_left_cancel₀ (hnonzero i) hi
    have hker : (m.domRestrict Q).ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have h := hrankM
    rw [heq, hker, finrank_bot, hv, hq] at h
    omega
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hsame : (m.domRestrict Q).ker = (r.domRestrict Q).ker := by
    ext w
    change (m.domRestrict Q) w = 0 ↔ (r.domRestrict Q) w = 0
    constructor
    · intro hw
      funext i
      change w.val i = 0
      have hi : u i.val * w.val i.val = 0 := congrFun hw i.val
      exact (mul_eq_zero.mp hi).resolve_left i.property
    · intro hw
      funext i
      change u i * w.val i = 0
      by_cases hi : i ∈ S
      · have hwi : w.val i = 0 := congrFun hw ⟨i, hi⟩
        rw [hwi, mul_zero]
      · have hui : u i = 0 := not_ne_iff.mp hi
        rw [hui, zero_mul]
  have hrankR := (r.domRestrict Q).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hrankR
  rw [hsame] at hrankM
  have hrank : finrank K (Q.map m) = finrank K (Q.map r) := by omega
  change finrank K (Q.map r) ≤ 2 ∧
    (finrank K (Q.map r) = 2 → ∃ z ∈ Y, z ≠ 0 ∧ ∀ i ∉ S, z i = 0)
  constructor
  · omega
  · intro hr
    have hsup := Submodule.finrank_mono (sup_le hle hyv)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (Q.map m) Y
    have hinter : Q.map m ⊓ Y ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot, hrank, hr, hy] at hdim
      omega
    obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
    have hzm : z ∈ Q.map m := hz.1
    refine ⟨z, hz.2, hzne, ?_⟩
    rcases hzm with ⟨w, _, rfl⟩
    intro i hi
    change u i * w i = 0
    have hui : u i = 0 := not_ne_iff.mp hi
    rw [hui, zero_mul]

#print axioms level_restrict_finrank_le_two

end Kernel21.D0
