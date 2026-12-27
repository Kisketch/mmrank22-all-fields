import R21.Match

set_option autoImplicit false

open Module
open scoped BigOperators

namespace R21.GSix

abbrev Probe (K : Type*) [Field K] := (Fin 3 → K) →ₗ[K] K

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]

/-- The selected column is first, and the other column is second. -/
theorem mixed_read_projection (star : (T →ₗ[K] K) × (T →ₗ[K] K))
    (haxis : star.1 = 0 ∨ star.2 ≠ 0) :
    ∃ P : ((T →ₗ[K] K) × (T →ₗ[K] K)) →ₗ[K] (T →ₗ[K] K),
      P star = 0 ∧ ∀ Z : T →ₗ[K] K, P (Z, 0) = Z := by
  rcases haxis with hzero | hnonzero
  · refine ⟨LinearMap.fst K (T →ₗ[K] K) (T →ₗ[K] K), hzero, fun _ => rfl⟩
  · have he : ∃ y : T, star.2 y ≠ 0 := by
      by_contra! h
      apply hnonzero
      apply LinearMap.ext
      intro y
      simpa using h y
    obtain ⟨y, hy⟩ := he
    let eval : (T →ₗ[K] K) →ₗ[K] K :=
      { toFun := fun Z => Z y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let detector := (star.2 y)⁻¹ • (eval.comp (LinearMap.snd K (T →ₗ[K] K) (T →ₗ[K] K)))
    let P := LinearMap.fst K (T →ₗ[K] K) (T →ₗ[K] K) - detector.smulRight star.1
    have hdet : detector star = 1 := by
      change (star.2 y)⁻¹ * star.2 y = 1
      exact inv_mul_cancel₀ hy
    refine ⟨P, ?_, ?_⟩
    · change star.1 - detector star • star.1 = 0
      rw [hdet, one_smul, sub_self]
    · intro Z
      change Z - detector (Z, 0) • star.1 = Z
      have hz : detector (Z, 0) = 0 := by
        change (star.2 y)⁻¹ * (0 : K) = 0
        exact mul_zero _
      rw [hz, zero_smul, sub_zero]

/-- One of the two coordinate axes admits projection away from the
    common error. If only the first column is nonzero, select the second. -/
theorem mixed_read_choose_axis (star : (T →ₗ[K] K) × (T →ₗ[K] K)) :
    (∃ P : ((T →ₗ[K] K) × (T →ₗ[K] K)) →ₗ[K] (T →ₗ[K] K),
      P star = 0 ∧ ∀ Z : T →ₗ[K] K, P (Z, 0) = Z) ∨
    (∃ P : ((T →ₗ[K] K) × (T →ₗ[K] K)) →ₗ[K] (T →ₗ[K] K),
      P star = 0 ∧ ∀ Z : T →ₗ[K] K, P (0, Z) = Z) := by
  by_cases hz : star.2 = 0
  · exact Or.inr ⟨LinearMap.snd K (T →ₗ[K] K) (T →ₗ[K] K), hz, fun _ => rfl⟩
  · exact Or.inl (mixed_read_projection star (Or.inr hz))

/-- The complete G8 reading on the selected axis, with both columns as
    linear functionals on the test row. Evaluate at the dual basis vectors,
    then remove the common error using the selected-axis projection. -/
theorem mixed_read_match_selected
    (v : Basis (Fin 3) K (Fin 3 → K)) (u : Fin 3 → Probe K)
    (alpha : Fin 3 → Probe K) (z : Fin 3 → T →ₗ[K] K) (s : Fin 3 → K)
    (W : Fin 3 → (T →ₗ[K] K) × (T →ₗ[K] K)) (star : (T →ₗ[K] K) × (T →ₗ[K] K))
    (f : Probe K) (g : Fin 3 → K)
    (haxis : star.1 = 0 ∨ star.2 ≠ 0)
    (hdual : ∀ k t : Fin 3, u k (v t) = if k = t then 1 else 0)
    (ha : ∀ h, alpha h ≠ 0)
    (hz : ∀ h, z h ≠ 0)
    (hdir : ∀ ⦃h h' : Fin 3⦄, h ≠ h' → ∀ c : K, z h ≠ c • z h')
    (hread : ∀ (h : Fin 3) (y : Fin 3 → K),
      alpha h y • (z h, 0) =
        s h • (∑ k : Fin 3, (u k y * alpha h (v k)) • W k) +
        (f y * g h) • star) :
    (∀ h, s h ≠ 0) ∧
    ∃ p : Equiv.Perm (Fin 3), ∀ h k, alpha h (v k) ≠ 0 ↔ k = p h := by
  classical
  obtain ⟨P, hstar, hretain⟩ := mixed_read_projection star haxis
  have hrow (h : Fin 3) : ∃ k, alpha h (v k) ≠ 0 := by
    by_contra! hzero
    apply ha h
    apply v.ext
    intro k
    simpa using hzero k
  have hprojected (h k : Fin 3) :
      alpha h (v k) • z h = (alpha h (v k) * s h) • P (W k) := by
    have he := congrArg P (hread h (v k))
    simp only [map_add, map_smul, map_sum, hstar, smul_zero, add_zero, hretain, hdual,
      ite_mul, one_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, smul_smul, mul_comm (s h)] at he
    exact he
  have hnonzero (h : Fin 3) : s h ≠ 0 := by
    intro hs
    obtain ⟨k,hk⟩ := hrow h
    have he := hprojected h k
    rw [hs, mul_zero, zero_smul] at he
    exact (smul_ne_zero hk (hz h)) he
  exact ⟨hnonzero, match_axis (fun h k => alpha h (v k)) z (fun k => P (W k))
    s hnonzero hrow hdir hprojected⟩

/-- Assemble the two scalar G8 readings, each valid on every test row,
    into the product of the two linear duals. -/
theorem mixed_read_columns
    (v : Fin 3 → Fin 3 → K) (u : Fin 3 → Probe K)
    (alpha : Fin 3 → Probe K) (z : Fin 3 → T →ₗ[K] K) (s : Fin 3 → K)
    (W : Fin 3 → (T →ₗ[K] K) × (T →ₗ[K] K))
    (star : (T →ₗ[K] K) × (T →ₗ[K] K)) (f : Probe K) (g : Fin 3 → K)
    (hfirst : ∀ (h : Fin 3) (y : Fin 3 → K) (x : T),
      alpha h y * z h x =
        s h * (∑ k : Fin 3, u k y * alpha h (v k) * (W k).1 x) +
        (f y * g h) * star.1 x)
    (hsecond : ∀ (h : Fin 3) (y : Fin 3 → K) (x : T),
      0 = s h * (∑ k : Fin 3, u k y * alpha h (v k) * (W k).2 x) +
        (f y * g h) * star.2 x) :
    ∀ (h : Fin 3) (y : Fin 3 → K),
      alpha h y • (z h, 0) =
        s h • (∑ k : Fin 3, (u k y * alpha h (v k)) • W k) +
        (f y * g h) • star := by
  intro h y
  apply Prod.ext
  · let P := LinearMap.fst K (T →ₗ[K] K) (T →ₗ[K] K)
    change P (alpha h y • (z h, 0)) =
      P (s h • (∑ k : Fin 3, (u k y * alpha h (v k)) • W k) + (f y * g h) • star)
    simp only [map_add, map_smul, map_sum]
    apply LinearMap.ext
    intro x
    simpa [P, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] using hfirst h y x
  · let P := LinearMap.snd K (T →ₗ[K] K) (T →ₗ[K] K)
    change P (alpha h y • (z h, 0)) =
      P (s h • (∑ k : Fin 3, (u k y * alpha h (v k)) • W k) + (f y * g h) • star)
    simp only [map_add, map_smul, map_sum]
    apply LinearMap.ext
    intro x
    simpa [P, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] using hsecond h y x

#print axioms mixed_read_projection
#print axioms mixed_read_match_selected

end R21.GSix
