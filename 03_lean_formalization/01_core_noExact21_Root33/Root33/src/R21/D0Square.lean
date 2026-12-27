import R21.D0Geometry

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

theorem square_budget (r : ℕ) (A : Submodule K (I → K)) (ha : finrank K A ≤ r) :
    2 * finrank K (A * A : Submodule K (I → K)) ≤ r * (r + 1) := by
  classical
  induction r generalizing A with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ha)]
    simp
  | succ n ih =>
    by_cases hz : A = ⊥
    · have h0 := ih A (by rw [hz, finrank_bot]; omega)
      exact h0.trans (Nat.mul_le_mul (by omega) (by omega))
    obtain ⟨x, hx, hn⟩ := A.ne_bot_iff.mp hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    change x i ≠ 0 at hi
    let B := A ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
    have hlt : B < A := lt_of_le_of_ne inf_le_left (fun h => hi ((h.symm ▸ hx : x ∈ B).2))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    let C := A.map (LinearMap.mulLeft K x)
    have hc : finrank K C ≤ finrank K A := Submodule.finrank_map_le _ _
    have split (y : I → K) (hy : y ∈ A) : ∃ (a : K) (z : I → K), z ∈ B ∧ y = z + a • x := by
      let a := y i / x i
      refine ⟨a, y - a • x, ⟨A.sub_mem hy (A.smul_mem _ hx), ?_⟩, (sub_add_cancel _ _).symm⟩
      change y i - a * x i = 0
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
    have hl : A * A ≤ B * B ⊔ C := by
      apply Submodule.mul_le.mpr
      intro y hy w hw
      obtain ⟨a, z, hz', he⟩ := split y hy
      obtain ⟨b, v, hv, hf⟩ := split w hw
      rw [he, add_mul, smul_mul_assoc]
      apply Submodule.add_mem
      · rw [hf, mul_add, mul_smul_comm, mul_comm z x]
        exact Submodule.mem_sup.mpr ⟨_, Submodule.mul_mem_mul hz' hv,
          _, C.smul_mem b ⟨z, hz'.1, rfl⟩, rfl⟩
      · exact Submodule.mem_sup_right (C.smul_mem a ⟨w, hw, rfl⟩)
    have ht := Submodule.finrank_sup_add_finrank_inf_eq (B * B) C
    have hb := (Submodule.finrank_mono hl).trans ((Nat.le_add_right _ _).trans ht.le)
    have hr := ih B (by omega)
    rw [Nat.mul_add (n+1), Nat.mul_one, Nat.add_mul n 1, Nat.one_mul]
    omega

namespace Pair
variable {d : Alg K I} (p : Pair d)

theorem common_bound (e : p.Frame) (s : Set p.J) (hs : p.stable s)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) (l : ℕ) (he : finrank K (p.rel s) ≤ l) :
    2 * (p.both s).ncard ≤ l * (l+1) := by
  classical
  exact (Nat.mul_le_mul_left 2 (p.common_square e s hs x y hx hy)).trans
    (square_budget l (p.rel s) he)

end Pair
end Kernel21.D0