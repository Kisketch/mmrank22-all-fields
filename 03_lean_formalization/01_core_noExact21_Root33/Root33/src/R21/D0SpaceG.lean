import R21.D0Transfer

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def spaceG : Submodule K (p.J → K) :=
  (p.readVLin p.r).range ⊔ (p.readVLin e.τ).range

noncomputable def parameterV : (p.J → K) →ₗ[K] Vec K where
  toFun w := (p.synth (p.readU e.t (Pi.single 0 1) * w))ᵀ 0
  map_add' x y := by simp [mul_add]; rfl
  map_smul' c x := by simp; rfl

theorem kerY (len : Fintype.card I = 21) : (p.readVLin p.r).ker = K ∙ p.z := by
  classical
  apply le_antisymm
  · intro x hx
    by_contra hn
    have h := p.count_DY len x hn
    have he : p.DY x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      exact hi.2 (congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi.1⟩)
    rw [he, Set.ncard_empty] at h
    omega
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    funext i
    change trace (d.V i.val * vecMulVec p.z p.r) = 0
    by_contra hn
    exact i.property (Or.inr hn)

theorem rankY (len : Fintype.card I = 21) :
    finrank K (p.readVLin p.r).range = 2 := by
  classical
  have h := (p.readVLin p.r).finrank_range_add_finrank_ker
  rw [p.kerY len, finrank_span_singleton p.hz, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem parameter_Y (x : Vec K) : p.parameterV e (p.readVLin p.r x) = 0 := by
  change (p.synth (p.readU e.t (Pi.single 0 1) * p.readV p.r x))ᵀ 0 = _
  rw [LinearMap.mem_ker.mp (p.four e _ x).2.2.1]
  rfl

theorem parameter_N (u : Vec K) : p.parameterV e (p.readVLin e.τ u) = u := by
  change (p.synth (p.readU e.t (Pi.single 0 1) * p.readV e.τ u))ᵀ 0 = _
  rw [(p.four e _ u).2.2.2]
  ext j
  simp [transpose_vecMulVec, vecMulVec_apply]

theorem rankG (len : Fintype.card I = 21) : finrank K (p.spaceG e) = 5 := by
  classical
  have ht : Function.LeftInverse (p.parameterV e) (p.readVLin e.τ) := p.parameter_N e
  have hd : Disjoint (p.readVLin p.r).range (p.readVLin e.τ).range := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨u, hu⟩
    have h := congrArg (p.parameterV e) hu
    rw [p.parameter_N, p.parameter_Y] at h
    rw [← hu, h, map_zero]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (p.readVLin p.r).range (p.readVLin e.τ).range
  rw [hd.eq_bot, finrank_bot, add_zero, p.rankY len, LinearMap.finrank_range_of_inj ht.injective,
    Module.finrank_pi, Fintype.card_fin] at hh
  exact hh

theorem expandG {w : p.J → K} (hw : w ∈ p.spaceG e) :
    ∃ y, w = p.readV p.r y + p.readV e.τ (p.parameterV e w) := by
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
  refine ⟨y, ?_⟩
  rw [map_add, p.parameter_Y, p.parameter_N, zero_add]
  rfl

theorem vanish_product_G (x : Vec K) {w : p.J → K} (hw : w ∈ p.spaceG e) :
    p.readU p.q x * w ∈ p.synth.ker := by
  obtain ⟨v, hv⟩ := p.expandG e hw
  rw [hv, mul_add]
  exact Submodule.add_mem _ (p.four e x v).1 (p.four e x _).2.1

theorem combine {w w' : p.J → K} (hw : w ∈ p.spaceE e) (hw' : w' ∈ p.spaceG e) :
    p.synth (w * w') = vecMulVec (p.parameterV e w') (p.parameter e w) := by
  obtain ⟨v, hv⟩ := p.expandG e hw'
  conv_lhs => rw [hv]
  rw [mul_add, map_add, LinearMap.mem_ker.mp (p.vanish_product e v hw), zero_add, p.outputE e hw]

end Kernel21.D0.Pair