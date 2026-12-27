import R21.D0Square
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem square_restriction_le_five (P R : Submodule K (J → K)) (hPR : P ≤ R)
    (h1 : (1 : J → K) ∈ P) (hgen : R ⊔ P * P = ⊤)
    (s : Set J) (D : (J → K) →ₗ[K] (s → K))
    (hD : ∀ w i, D w i = w i.val)
    (hP : finrank K (P.map D) ≤ 2) (hR : finrank K (R.map D) ≤ 4) :
    s.ncard ≤ 5 := by
  let A := P.map D
  let B := R.map D
  have hsub : A ≤ B := Submodule.map_mono hPR
  have hA : (1 : s → K) ∈ A := ⟨1,h1,by funext i; rw [hD]; rfl⟩
  have hself : A ≤ A * A := by
    intro w hw
    simpa using (Submodule.mul_mem_mul hA hw : (1 : s → K) * w ∈ A * A)
  have hall : B ⊔ A*A = ⊤ := by
    have hle : R ⊔ P * P ≤ (B ⊔ A*A).comap D := by
      apply sup_le
      · intro w hw; exact Submodule.mem_sup_left ⟨w,hw,rfl⟩
      · apply Submodule.mul_le.mpr
        intro u hu v hv
        change D (u*v) ∈ B ⊔ A*A
        have hmul : D (u*v) = D u * D v := by
          funext i; simp only [hD,Pi.mul_apply]
        rw [hmul]
        exact Submodule.mem_sup_right
          (Submodule.mul_mem_mul (show D u ∈ A from ⟨u,hu,rfl⟩) (show D v ∈ A from ⟨v,hv,rfl⟩))
    rw [hgen] at hle
    apply top_unique
    intro w _
    let z := fun i : J => if hi : i ∈ s then w ⟨i,hi⟩ else 0
    have he : D z = w := by
      funext i; rw [hD]; exact dif_pos i.property
    exact he ▸ (show D z ∈ B ⊔ A*A from hle (show z ∈ (⊤ : Submodule K (J → K)) from Submodule.mem_top))
  have hl := Submodule.finrank_mono (le_inf hsub hself)
  have he := Submodule.finrank_sup_add_finrank_inf_eq B (A*A)
  rw [hall,finrank_top,Module.finrank_pi,Set.fintypeCard_eq_ncard] at he
  change finrank K A ≤ 2 at hP
  change finrank K B ≤ 4 at hR
  have hsq := square_budget (finrank K A) A le_rfl
  have hcases : finrank K A = 0 ∨ finrank K A = 1 ∨ finrank K A = 2 := by omega
  rcases hcases with hh|hh|hh <;> rw [hh] at hsq <;> omega

#print axioms square_restriction_le_five
end Kernel21.D0
