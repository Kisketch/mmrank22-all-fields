import R21.D0Omission

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem kerX (len : Fintype.card I = 21) : (p.readULin p.q).ker = K ∙ p.a := by
  classical
  apply le_antisymm
  · intro x hx
    by_contra hn
    have h := p.count_DX len x hn
    have he : p.DX x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      exact hi.2 (congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi.1⟩)
    rw [he, Set.ncard_empty] at h
    omega
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    funext i
    change trace (d.U i.val * vecMulVec p.q p.a) = 0
    by_contra hn
    exact i.property (Or.inl hn)

theorem rankX (len : Fintype.card I = 21) :
    finrank K (p.readULin p.q).range = 2 := by
  classical
  have h := (p.readULin p.q).finrank_range_add_finrank_ker
  rw [p.kerX len, finrank_span_singleton p.ha, Module.finrank_pi, Fintype.card_fin] at h
  omega

theorem parameter_X (x : Vec K) : p.parameter e (p.readULin p.q x) = 0 := by
  change p.synth (p.readU p.q x * p.readV e.τ (Pi.single 0 1)) 0 = _
  rw [LinearMap.mem_ker.mp (p.four e x _).2.1]
  rfl

theorem parameter_T (u : Vec K) : p.parameter e (p.readULin e.t u) = u := by
  change p.synth (p.readU e.t u * p.readV e.τ (Pi.single 0 1)) 0 = _
  rw [(p.four e u _).2.2.2]
  ext j
  simp [vecMulVec_apply]

theorem rankE (len : Fintype.card I = 21) : finrank K (p.spaceE e) = 5 := by
  classical
  have ht : Function.LeftInverse (p.parameter e) (p.readULin e.t) := p.parameter_T e
  have hd : Disjoint (p.readULin p.q).range (p.readULin e.t).range := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨u, hu⟩
    have h := congrArg (p.parameter e) hu
    rw [p.parameter_T, p.parameter_X] at h
    rw [← hu, h, map_zero]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (p.readULin p.q).range (p.readULin e.t).range
  rw [hd.eq_bot, finrank_bot, add_zero, p.rankX len, LinearMap.finrank_range_of_inj ht.injective,
    Module.finrank_pi, Fintype.card_fin] at hh
  exact hh

theorem vanish_product (x : Vec K) {w : p.J → K} (hw : w ∈ p.spaceE e) :
    w * p.readV p.r x ∈ p.synth.ker := by
  obtain ⟨u, hu⟩ := p.expandE e hw
  rw [hu, add_mul]
  exact Submodule.add_mem _ (p.four e u x).1 (p.four e _ x).2.2.1

end Kernel21.D0.Pair