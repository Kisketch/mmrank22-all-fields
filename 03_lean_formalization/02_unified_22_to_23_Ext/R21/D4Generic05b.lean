import R21.D0Square

set_option autoImplicit false

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Infinite K] [Finite J]

/-- Over an infinite field, a pencil has a member with the union support. -/
theorem pencil_union_support (u v : J → K) :
    ∃ a b : K, ∀ i : J, (a • u + b • v) i ≠ 0 ↔ u i ≠ 0 ∨ v i ≠ 0 := by
  classical
  let S : Submodule K (J → K) := Submodule.span K ({u, v} : Set (J → K))
  let T := {i : J // u i ≠ 0 ∨ v i ≠ 0}
  let f : T → Module.Dual K (J → K) := fun i => LinearMap.proj i.val
  have hex : ∀ i : T, ∃ x ∈ S, f i x ≠ 0 := by
    intro i
    rcases i.property with hu | hv
    · refine ⟨u, Submodule.subset_span (by simp), ?_⟩
      exact hu
    · refine ⟨v, Submodule.subset_span (by simp), ?_⟩
      exact hv
  obtain ⟨x, hx, hne⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists S f hex
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
  refine ⟨a, b, fun i => ?_⟩
  constructor
  · intro hi
    by_contra h
    have hu : u i = 0 := by simpa using (not_or.mp h).1
    have hv : v i = 0 := by simpa using (not_or.mp h).2
    apply hi
    simp [hu, hv]
  · intro hi
    have h := hne ⟨i, hi⟩
    change x i ≠ 0 at h
    rw [hab]
    exact h

#print axioms pencil_union_support

end Kernel21.D0