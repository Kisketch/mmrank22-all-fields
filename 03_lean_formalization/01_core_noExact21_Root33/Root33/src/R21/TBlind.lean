import R21.TEraseCommon
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem blind (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (b : PhysicalAtom d) (k : Fin 21) (hk : k ∈ b.support)
    (w : firstD d η) (hw : w.val k = 0)
    (hfree : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (i : Fin 21) (hi : i ∉ b.support) (hz : w.val i = 0)
    (C : Mat K) (hc : C ∈ envelope d η) : d.toCoefficients.gamma C i = 0 := by
  have h1 := c.one_mem
  rw [hf] at h1
  let g := d.toCoefficients.gamma b.test
  have hg : g ∈ firstD d η := b.test_mem_conductor η hn h1
  have h0 : w.val ≠ 0 := fun h => one_ne_zero (hfree 1 (by rw [h,mul_zero]))
  have hli : LinearIndependent K ![g,w.val] := by
    rw [linearIndependent_fin2]
    refine ⟨h0,?_⟩
    intro r he
    change r • w.val = g at he
    apply hk
    change g k = 0
    rw [← he,Pi.smul_apply,hw,smul_zero]
  have hl : Submodule.span K (Set.range ![g,w.val]) ≤ firstD d η := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact hg
    · exact w.property
  have heq := Submodule.eq_of_le_of_finrank_eq hl
    (by rw [finrank_span_eq_card hli,Fintype.card_fin];exact (congrArg Prod.fst ht).symm)
  rw [show Set.range ![g,w.val] = {g,w.val} by ext x;simp [eq_comm,or_comm]] at heq
  have hgi : g i = 0 := not_ne_iff.mp hi
  let F := (LinearMap.proj i : (Fin 21 → K) →ₗ[K] K)
  have hh : d.toCoefficients.alphaOn (coordinateHyperplane η) * firstD d η ≤ F.ker := by
    apply Submodule.mul_le.mpr
    intro x _ y hy
    rw [← heq] at hy
    obtain ⟨r,s,he⟩ := Submodule.mem_span_pair.mp hy
    change x i * y i = 0
    rw [← he,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hgi,hz,smul_zero,smul_zero,zero_add,mul_zero]
  exact hh hc

#print axioms blind
end R21.Pole
