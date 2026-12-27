import R21.D0Square

set_option autoImplicit false

namespace Kernel21.D0

variable {K J : Type*} [Field K] [Fintype J]

theorem d4Split05_exists_section (D V R : Submodule K (J → K))
    (hsup : D ⊔ V = R) :
    ∃ σ : R →ₗ[K] D, ∀ w : R, w.val - (σ w).val ∈ V := by
  classical
  let addMap : (D × V) →ₗ[K] (J → K) :=
    D.subtype.comp (LinearMap.fst K D V) + V.subtype.comp (LinearMap.snd K D V)
  let sumMap : (D × V) →ₗ[K] R :=
    addMap.codRestrict R fun p => by
      change p.1.val + p.2.val ∈ R
      rw [← hsup]
      exact Submodule.mem_sup.mpr ⟨_, p.1.property, _, p.2.property, rfl⟩
  have hsurj : Function.Surjective sumMap := by
    intro w
    have hw : w.val ∈ D ⊔ V := hsup.symm ▸ w.property
    obtain ⟨d, hd, v, hv, heq⟩ := Submodule.mem_sup.mp hw
    refine ⟨(⟨d, hd⟩, ⟨v, hv⟩), Subtype.ext ?_⟩
    change d + v = w.val
    exact heq
  obtain ⟨sectionMap, hsection⟩ :=
    sumMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨(LinearMap.fst K D V).comp sectionMap, ?_⟩
  intro w
  have hsum := congrArg (fun f : R →ₗ[K] R => (f w).val) hsection
  change (sectionMap w).1.val + (sectionMap w).2.val = w.val at hsum
  change w.val - (sectionMap w).1.val ∈ V
  rw [← hsum]
  have hcancel :
      ((sectionMap w).1.val + (sectionMap w).2.val) - (sectionMap w).1.val =
        (sectionMap w).2.val := by
    abel
  rw [hcancel]
  exact (sectionMap w).2.property

theorem d4Split05_mixed_residual {D V R : Submodule K (J → K)}
    (σ : R →ₗ[K] D) (hσ : ∀ w : R, w.val - (σ w).val ∈ V)
    (hmul : ∀ d ∈ D, ∀ v ∈ V, d * v ∈ R)
    (w : R) (u : D) :
    w.val * u.val - (σ w).val * u.val ∈ R := by
  rw [← sub_mul, mul_comm (w.val - (σ w).val) u.val]
  exact hmul u.val u.property (w.val - (σ w).val) (hσ w)

#print axioms d4Split05_exists_section
#print axioms d4Split05_mixed_residual

end Kernel21.D0
