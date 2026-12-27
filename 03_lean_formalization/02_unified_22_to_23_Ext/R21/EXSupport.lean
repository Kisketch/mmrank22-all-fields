import R21.EXRel
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

structure Defect (d : Full K) (η : Col K) extends Exceptional d η where
  generic : MatrixColumnGeneric d.U η
  k : Word K
  hk : k ∈ Rel d η
  kn : k ≠ 0
  supp : ∀ j, k j ≠ 0 → Active toExceptional.H j

namespace Defect
variable (p : Defect d η)
def highSet := {j | p.k j ≠ 0}
theorem inside : p.highSet ⊆ G d η := by
  intro j hj
  obtain ⟨w,hw,hn⟩ := p.supp j hj
  exact ⟨w,hw.1,hn⟩

theorem low (j : Fin 21) (hj : j ∈ G d η) (hz : p.k j = 0) : Low d η j := by
  apply p.simple p.generic j hj
  intro y
  have hh (v : Word K) (hv : v ∈ Rel d η) : v j = 0 := by
    by_contra he
    exact p.kn (p.five.rel_zero hv p.hk j he hz)
  exact ⟨hh _ (p.relations y).1,hh _ (p.relations y).2⟩

theorem nonsmall (j : Fin 21) (hj : j ∈ p.highSet) : ¬ Low d η j := by
  intro h
  obtain ⟨s,hs⟩ := h
  have hprop (y : Col K) : d.U j *ᵥ y = (s ⬝ᵥ y) • (d.U j *ᵥ η) := by
    have he := congrArg (fun A : Box K => A *ᵥ y) hs
    simpa only [vecMulVec_mulVec,op_smul_eq_smul] using he.symm
  have hz (y : Col K) : p.first y j = 0 ∧ p.second y j = 0 := by
    have h1 := congrFun p.slice.rec₁ j
    have h2 := congrFun p.slice.rec₂ j
    rw [Pi.mul_apply,Pi.mul_apply] at h1 h2
    obtain ⟨ha,hb,hc⟩ := p.reads j
    simp only [Exceptional.first,Exceptional.second,Pi.sub_apply,Pi.mul_apply,Exceptional.read,hprop y,
      dotProduct_smul,ha,hb,hc,smul_eq_mul]
    constructor
    · linear_combination (s ⬝ᵥ y) * h1
    · linear_combination (s ⬝ᵥ y) * h2
  apply p.bad
  intro i hi
  apply p.simple p.generic i hi
  intro y
  obtain ⟨h1,h2⟩ := p.relations y
  exact ⟨congrFun (p.five.rel_zero p.hk h1 j hj (hz y).1) i,
    congrFun (p.five.rel_zero p.hk h2 j hj (hz y).2) i⟩

theorem high_nonempty : p.highSet.Nonempty := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp p.kn
  exact ⟨j,hj⟩

theorem proportional (j : Fin 21) (hj : j ∈ p.highSet) (q : Col K)
    (hq : d.U j *ᵥ q = 0) (i : Fin 21) (hi : i ∈ G d η) :
    ∃ a : K, d.U i *ᵥ q = a • (d.U i *ᵥ η) := by
  have h0 : p.first q j = 0 ∧ p.second q j = 0 := by
    simp [Exceptional.first,Exceptional.second,Exceptional.read,hq]
  by_cases hk : p.k i = 0
  · obtain ⟨r,hr⟩ := p.low i hi hk
    refine ⟨r ⬝ᵥ q,?_⟩
    have he := congrArg (fun A : Box K => A *ᵥ q) hr
    simpa only [vecMulVec_mulVec,op_smul_eq_smul] using he.symm
  exact p.low_eq i (p.supp i hk) q
    (congrFun (p.five.rel_zero p.hk (p.relations q).1 j hj h0.1) i)
    (congrFun (p.five.rel_zero p.hk (p.relations q).2 j hj h0.2) i)

include p
theorem act_lt : finrank K (activeSpan d η) < (G d η).ncard := by
  have hle := d.toCoefficients.finrank_physicalContractionSpan_le η (G d η)
  by_contra! hle'
  have hi : LinearIndependent K (fun i : G d η => d.toCoefficients.physicalContraction η i.val) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.fintypeCard_eq_ncard]
    exact le_antisymm hle' hle
  have hh := LinearMap.mem_ker.mp p.hk
  rw [Fintype.linearCombination_apply] at hh
  have he : ∑ j : G d η, p.k j.val • d.toCoefficients.physicalContraction η j.val = 0 := by
    rw [← hh]
    symm
    apply Finset.sum_congr_set (G d η) _ _ (fun _ _ => rfl)
    intro i h
    have hz : p.k i = 0 := by by_contra hn;exact h (p.inside hn)
    rw [hz,zero_smul]
  obtain ⟨i,hj⟩ := p.high_nonempty
  exact hj (Fintype.linearIndependent_iff.mp hi (fun j : G d η => p.k j.val) he ⟨i,p.inside hj⟩)

theorem act_large : 16 ≤ (G d η).ncard := p.five.rankActive.trans_lt p.act_lt

end Defect
end R21.W
