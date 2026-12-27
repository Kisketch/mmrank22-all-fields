import R21.D4Span05
set_option autoImplicit false
open Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem small_support_restriction (X Y Q R D : Submodule K (J → K))
    (_hX : finrank K X = 2) (hQ : finrank K Q = 5)
    (hR : finrank K R = 6) (_hY : finrank K Y = 2)
    (_hOneX : (1 : J → K) ∈ X) (hOneQ : (1 : J → K) ∈ Q)
    (hSum : R = X ⊔ Q) (hDQ : D ≤ Q) (hTotal : R ⊔ D * Q = ⊤)
    (u : J → K) :
    let s : Set J := {i | u i ≠ 0}
    ∀ (L : (J → K) →ₗ[K] (s → K)),
      (∀ w i, L w i = w i.val) →
      finrank K (Q.map L) ≤ 2 →
      s.ncard ≤ 4 ∧ (finrank K (Q.map L) ≤ 1 → s.ncard ≤ 2) := by
  dsimp only
  let s : Set J := {i | u i ≠ 0}
  intro L hL hSmall
  let A := Q.map L
  let B := R.map L
  have hQR : Q ≤ R := by
    rw [hSum]
    exact le_sup_right
  have hSelfTotal : R ⊔ Q * Q = ⊤ := by
    apply top_unique
    rw [← hTotal]
    refine sup_le le_sup_left (Submodule.mul_le.mpr ?_)
    intro d hd q hq
    exact Submodule.mem_sup_right (Submodule.mul_mem_mul (hDQ hd) hq)
  have hSub : A ≤ B := Submodule.map_mono hQR
  have hOneA : (1 : s → K) ∈ A := ⟨1, hOneQ, by funext i; rw [hL]; rfl⟩
  have hSelf : A ≤ A * A := by
    intro w hw
    simpa using (Submodule.mul_mem_mul hOneA hw : (1 : s → K) * w ∈ A * A)
  have hAll : B ⊔ A * A = ⊤ := by
    have hContain : R ⊔ Q * Q ≤ (B ⊔ A * A).comap L := by
      apply sup_le
      · intro w hw
        exact Submodule.mem_sup_left ⟨w, hw, rfl⟩
      · apply Submodule.mul_le.mpr
        intro p hp q hq
        change L (p * q) ∈ B ⊔ A * A
        have hMul : L (p * q) = L p * L q := by
          funext i
          simp only [hL, Pi.mul_apply]
        rw [hMul]
        exact Submodule.mem_sup_right
          (Submodule.mul_mem_mul (show L p ∈ A from ⟨p, hp, rfl⟩)
            (show L q ∈ A from ⟨q, hq, rfl⟩))
    rw [hSelfTotal] at hContain
    apply top_unique
    intro w _
    let z := fun i : J => if hi : i ∈ s then w ⟨i, hi⟩ else 0
    have hImage : L z = w := by
      funext i
      rw [hL]
      exact dif_pos i.property
    exact hImage ▸ (show L z ∈ B ⊔ A * A from
      hContain (show z ∈ (⊤ : Submodule K (J → K)) from Submodule.mem_top))
  have hCodim := rank_map_codim Q R hQR L
  rw [hQ, hR] at hCodim
  change finrank K B + 5 ≤ 6 + finrank K A at hCodim
  have hInf := Submodule.finrank_mono (le_inf hSub hSelf)
  have hDimension := Submodule.finrank_sup_add_finrank_inf_eq B (A * A)
  rw [hAll, finrank_top, Module.finrank_pi, Set.fintypeCard_eq_ncard] at hDimension
  change s.ncard + finrank K ↥(B ⊓ A * A) = finrank K B + finrank K (A * A) at hDimension
  have hSquare := square_budget (finrank K A) A le_rfl
  change finrank K A ≤ 2 at hSmall
  have hCases : finrank K A = 0 ∨ finrank K A = 1 ∨ finrank K A = 2 := by omega
  change s.ncard ≤ 4 ∧ (finrank K A ≤ 1 → s.ncard ≤ 2)
  constructor
  · rcases hCases with h | h | h <;> rw [h] at hSquare <;> omega
  · intro hSmaller
    change finrank K A ≤ 1 at hSmaller
    rcases hCases with h | h | h <;> rw [h] at hSquare <;> omega

#print axioms small_support_restriction
end Kernel21.D0