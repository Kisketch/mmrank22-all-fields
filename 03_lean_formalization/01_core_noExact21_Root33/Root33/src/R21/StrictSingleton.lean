import R21.StrictThree

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K] {d : Alg21 K}

theorem adjacent_unique (a : PhysicalAtom d) (b : PhysicalAtom d.rotate) :
    (a.support ∩ b.support).Subsingleton := by
  obtain ⟨v,hv⟩ := b.exists_basis
  obtain ⟨r,hr0⟩ : ∃ r, b.first r ≠ 0 := by simpa [funext_iff] using b.first_ne_zero
  have aux (i : b.support) (hi : i.val ∈ a.support) :
      ∃ k : K, k ≠ 0 ∧ b.first r • v i = k • a.last := by
    obtain ⟨rows,hr⟩ := a.V_mem hi
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (rows r).property
    have hw : d.V i.val r = k • a.last := (congrFun hr r).symm.trans hk.symm
    have he : d.V i.val = vecMulVec b.first (v i) := hv i
    rw [he] at hw
    have hx : b.first r • v i = k • a.last := hw
    refine ⟨k,?_,hx⟩
    intro h0
    rw [h0,zero_smul] at hx
    exact smul_ne_zero hr0 (v.ne_zero i) hx
  rintro i ⟨hia,hib⟩ j ⟨hja,hjb⟩
  let x : b.support := ⟨i,hib⟩
  let y : b.support := ⟨j,hjb⟩
  obtain ⟨k,_,hk⟩ := aux x hia
  obtain ⟨l,hl0,hl⟩ := aux y hja
  have he : l • (b.first r • v x) = k • (b.first r • v y) := by
    rw [hk,hl,smul_comm]
  by_contra hne
  have hxy : x ≠ y := fun eq => hne (congrArg Subtype.val eq)
  have ht := congrArg (v.coord x) he
  simp only [map_smul, Basis.coord_apply, v.repr_self_apply, ite_true,
    if_neg hxy.symm, if_neg hxy, smul_eq_mul, mul_one, mul_zero] at ht
  exact mul_ne_zero hl0 hr0 ht

theorem triple_singleton (a : PhysicalAtom d) (b : PhysicalAtom d.rotate)
    (c : PhysicalAtom d.rotate.rotate) :
    ∃ i : Fin 21, a.support ∩ b.support = {i} ∧ b.support ∩ c.support = {i} ∧
      c.support ∩ a.support = {i} := by
  obtain ⟨i,hb,hc⟩ := adjacent b c
  have ha := common a b c hb hc
  have one (t : Set (Fin 21)) (ht : t.Subsingleton) (hi : i ∈ t) : t = {i} := by
    ext j
    exact ⟨fun hj => ht hj hi, fun h => (Set.mem_singleton_iff.mp h).symm ▸ hi⟩
  exact ⟨i,one _ (adjacent_unique a b) ⟨ha,hb⟩,one _ (adjacent_unique b c) ⟨hb,hc⟩,
    one _ (adjacent_unique c a) ⟨hc,ha⟩⟩

#print axioms adjacent_unique
#print axioms triple_singleton
end R21.Pure
