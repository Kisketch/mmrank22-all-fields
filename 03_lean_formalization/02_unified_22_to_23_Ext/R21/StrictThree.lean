import R21.D0FinalAll
import R21.PairReturn
import MMRank.PhysicalAtomFamilies

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K] {d : Alg21 K}

theorem adjacent (a : PhysicalAtom d) (b : PhysicalAtom d.rotate) :
    (a.support ∩ b.support).Nonempty := by
  by_contra h
  have hd : Disjoint a.support b.support :=
    Set.disjoint_left.mpr (fun _ hi hj => h ⟨_,hi,hj⟩)
  let x : Kernel21.D0.Pair d.rotate.rotate :=
    ⟨a.first,a.last,b.first,b.last,a.first_ne_zero,a.last_ne_zero,
      b.first_ne_zero,b.last_ne_zero,a.card_support,b.card_support,hd⟩
  exact x.disjoint_strict_mixed_impossible rfl

theorem common (a : PhysicalAtom d) (b : PhysicalAtom d.rotate)
    (c : PhysicalAtom d.rotate.rotate) {i : Fin 21}
    (hb : i ∈ b.support) (hc : i ∈ c.support) : i ∈ a.support := by
  have h1 := (a.inter_nonempty_iff b).mp (adjacent a b)
  have h2 := (c.inter_nonempty_iff a).mp (adjacent c a)
  obtain ⟨v,hv⟩ := c.exists_basis
  let j : c.support := ⟨i,hc⟩
  have he : d.W i = vecMulVec c.first (v j) := hv j
  have hv0 : v j ≠ 0 := v.ne_zero j
  obtain ⟨rows,hr⟩ := b.V_mem hb
  obtain ⟨r,hr0⟩ : ∃ r, c.first r ≠ 0 := by simpa [funext_iff] using c.first_ne_zero
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (rows r).property
  have hrow : c.first r • v j = k • b.last := by
    have hw : d.W i r = k • b.last := (congrFun hr r).symm.trans hk.symm
    rw [he] at hw
    exact hw
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hrow
    exact smul_ne_zero hr0 hv0 hrow
  have hne : v j ⬝ᵥ a.first ≠ 0 := by
    intro hz
    have hx := congrArg (fun w : ProfileCol K => w ⬝ᵥ a.first) hrow
    rw [smul_dotProduct,smul_dotProduct,hz,smul_zero,smul_eq_mul] at hx
    exact mul_ne_zero hk0 h1 hx.symm
  change trace (d.W i * vecMulVec a.first a.last) ≠ 0
  rw [he,mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,
    smul_dotProduct,smul_eq_mul,dotProduct_comm c.first a.last]
  exact mul_ne_zero hne h2

theorem unique_support (b : PhysicalAtom d.rotate) (c : PhysicalAtom d.rotate.rotate)
    (a a' : PhysicalAtom d) : a.support = a'.support := by
  obtain ⟨i,hb,hc⟩ := adjacent b c
  exact (a.support_eq_or_disjoint a').resolve_right
    (fun hd => Set.disjoint_left.mp hd (common a b c hb hc) (common a' b c hb hc))

theorem Two.atom (h : Two d) : Nonempty (PhysicalAtom d) := by
  obtain ⟨p,s,_,_,hp,_,_,_,hc,_⟩ := h.ordered
  exact ⟨⟨p,s,hp.1,hp.2.1,hc⟩⟩

theorem Two.three_four (h : Two d) (hb : Nonempty (PhysicalAtom d.rotate))
    (hc : Nonempty (PhysicalAtom d.rotate.rotate)) :
    ∃ p s q t, Test d p s ∧ Test d q t ∧ (∀ k : K, q ≠ k • p) ∧
      Disjoint (labels d p s) (labels d q t) ∧ (labels d p s).ncard = 3 ∧
      (labels d q t).ncard = 4 := by
  obtain ⟨p,s,q,t,hp,hq,hi,hd,h3,h4⟩ := h.ordered
  refine ⟨p,s,q,t,hp,hq,hi,hd,h3,h4.resolve_left ?_⟩
  intro hx
  let a : PhysicalAtom d := ⟨p,s,hp.1,hp.2.1,h3⟩
  let a' : PhysicalAtom d := ⟨q,t,hq.1,hq.2.1,hx⟩
  obtain ⟨b⟩ := hb
  obtain ⟨c⟩ := hc
  obtain ⟨i,hi',hj⟩ := adjacent b c
  exact Set.disjoint_left.mp hd (common a b c hi' hj) (common a' b c hi' hj)

#print axioms adjacent
#print axioms common
#print axioms unique_support
#print axioms Two.three_four
end R21.Pure
