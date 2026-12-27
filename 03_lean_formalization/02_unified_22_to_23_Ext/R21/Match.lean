import R21.BA

set_option autoImplicit false

open Module
namespace R21.GSix

/-- Extract the bijection between ordinary groups and axis summands.
    The equality is the coefficient equation after the common error term
    has been removed in the quotient. -/
theorem match_axis
    {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    (a : Fin 3 → Fin 3 → K) (z w : Fin 3 → D) (s : Fin 3 → K)
    (hs : ∀ h, s h ≠ 0)
    (hrow : ∀ h, ∃ k, a h k ≠ 0)
    (hdir : ∀ ⦃h h' : Fin 3⦄, h ≠ h' → ∀ c : K, z h ≠ c • z h')
    (hread : ∀ h k, a h k • z h = (a h k * s h) • w k) :
    ∃ p : Equiv.Perm (Fin 3), ∀ h k, a h k ≠ 0 ↔ k = p h := by
  classical
  have heq (h k : Fin 3) (ha : a h k ≠ 0) : z h = s h • w k := by
    have he := congrArg (fun m : D => (a h k)⁻¹ • m) (hread h k)
    rw [← smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, one_smul] at he
    exact he
  have disjoint (h h' k : Fin 3) (ha : a h k ≠ 0) (ha' : a h' k ≠ 0) : h = h' := by
    by_contra hne
    apply hdir hne (s h * (s h')⁻¹)
    rw [heq h k ha, heq h' k ha', smul_smul, mul_assoc, inv_mul_cancel₀ (hs h'), mul_one]
  choose p hp using hrow
  have hinj : Function.Injective p := by
    intro h h' hh
    exact disjoint h h' (p h) (hp h) (hh ▸ hp h' : a h' (p h) ≠ 0)
  have hsurj := Finite.surjective_of_injective hinj
  let q := Equiv.ofBijective p ⟨hinj, hsurj⟩
  refine ⟨q, fun h k => ?_⟩
  change a h k ≠ 0 ↔ k = p h
  constructor
  · intro hk
    obtain ⟨h',rfl⟩ := hsurj k
    have hh := disjoint h h' (p h') hk (hp h')
    rw [hh]
  · rintro rfl
    exact hp h

#print axioms match_axis
end R21.GSix