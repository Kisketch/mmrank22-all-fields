import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

private theorem projected_dark_zero_iff (w : p.J → K) :
    coordinateProjection K p.darkᶜ w = 0 ↔ w ∈ p.block p.dark := by
  classical
  change _ ↔ w ∈ coordinateSection K (⊤ : Submodule K (p.J → K)) p.dark
  rw [mem_coordinateSection]
  constructor
  · intro hz
    refine ⟨Submodule.mem_top, fun j hj => ?_⟩
    simpa [hj] using congrFun hz j
  · rintro ⟨_, hz⟩
    ext j
    by_cases hj : j ∈ p.dark
    · simp [hj]
    · simp [hj, hz j hj]

private theorem projected_dark_kernel_inf (hd : p.dark.ncard = 3)
    (hr : finrank K (p.image p.dark) = 3) :
    p.synth.ker ⊓ (coordinateProjection K p.darkᶜ).ker = ⊥ := by
  classical
  have hdim := p.card_rel p.dark
  rw [hd, hr] at hdim
  have hzero : coordinateSection K p.synth.ker p.dark = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have he : p.synth.ker ⊓ (coordinateProjection K p.darkᶜ).ker =
      coordinateSection K p.synth.ker p.dark := by
    ext w
    rw [Submodule.mem_inf, LinearMap.mem_ker (f := coordinateProjection K p.darkᶜ), p.projected_dark_zero_iff,
      mem_coordinateSection]
    change (_ ∧ w ∈ coordinateSection K (⊤ : Submodule K (p.J → K)) p.dark) ↔ _
    rw [mem_coordinateSection]
    simp
  exact he.trans hzero

/-- Projection off the dark coordinates is injective on synthesis relations. -/
theorem projected_dark_inj (hd : p.dark.ncard = 3)
    (hr : finrank K (p.image p.dark) = 3) :
    Set.InjOn (coordinateProjection K p.darkᶜ) (p.synth.ker : Set (p.J → K)) := by
  intro u hu v hv heq
  have hsub : u - v ∈ p.synth.ker ⊓ (coordinateProjection K p.darkᶜ).ker := by
    refine ⟨p.synth.ker.sub_mem hu hv, LinearMap.mem_ker.mpr ?_⟩
    rw [map_sub,heq,sub_self]
  rw [p.projected_dark_kernel_inf hd hr, Submodule.mem_bot] at hsub
  exact sub_eq_zero.mp hsub

/-- The projected synthesis relations have dimension six. -/
theorem projected_dark_rank (len : Fintype.card I = 21) (hd : p.dark.ncard = 3)
    (hr : finrank K (p.image p.dark) = 3) :
    finrank K (p.synth.ker.map (coordinateProjection K p.darkᶜ)) = 6 := by
  classical
  let f := coordinateProjection K p.darkᶜ
  change finrank K (p.synth.ker.map f) = 6
  have h := (f.domRestrict p.synth.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq p.synth.ker, Submodule.map_comap_subtype,
    p.projected_dark_kernel_inf hd hr, finrank_bot, add_zero, p.rank_kernel len] at h
  exact h

/-- Membership in the dark synthesis image can be tested on the visible coordinates. -/
theorem synth_mem_dark_iff_projected (w : p.J → K) :
    p.synth w ∈ p.image p.dark ↔
      coordinateProjection K p.darkᶜ w ∈ p.synth.ker.map (coordinateProjection K p.darkᶜ) := by
  classical
  let f := coordinateProjection K p.darkᶜ
  change p.synth w ∈ (p.block p.dark).map p.synth ↔ f w ∈ p.synth.ker.map f
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzero : f z = 0 := (p.projected_dark_zero_iff z).2 hz
    refine ⟨w - z, ?_, ?_⟩
    · change p.synth (w - z) = 0
      rw [map_sub,heq,sub_self]
    · rw [map_sub, hzero, sub_zero]
  · rintro ⟨v, hv, heq⟩
    have hzero : f (w - v) = 0 := by rw [map_sub, heq, sub_self]
    refine ⟨w - v, (p.projected_dark_zero_iff (w - v)).1 hzero, ?_⟩
    change p.synth v = 0 at hv
    rw [map_sub, hv, sub_zero]

end Kernel21.D0.Pair

#print axioms Kernel21.D0.Pair.projected_dark_inj
#print axioms Kernel21.D0.Pair.projected_dark_rank
#print axioms Kernel21.D0.Pair.synth_mem_dark_iff_projected
