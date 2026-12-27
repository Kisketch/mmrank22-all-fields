import R21.TLiftCost
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

noncomputable abbrev firstD (d : Alg21 K) (η : ProfileCol K) :=
  conductor d.toCoefficients.gamma.range (d.toCoefficients.alphaOn (coordinateHyperplane η))

theorem free_word [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (b : PhysicalAtom d) :
    ∃ w : firstD d η, ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0 := by
  have h1 := c.one_mem
  rw [hf] at h1
  let M := d.toCoefficients.alphaOn (coordinateHyperplane η)
  let D := firstD d η
  have hd : finrank K D = 2 := congrArg Prod.fst ht
  have he : finrank K (M*D) = 4 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) ht
  have hp := b.isPointWord η hn h1
  have hs : Submodule.span K {d.toCoefficients.gamma b.test} < D := by
    apply lt_of_le_of_ne
    · rw [Submodule.span_singleton_le_iff_mem]
      exact b.test_mem_conductor η hn h1
    · intro hz
      rw [← hz,finrank_span_singleton hp.1] at hd
      omega
  obtain ⟨w,hw,hnot⟩ := IsConcreteLE.exists_of_lt hs
  have hw0 : w ≠ 0 := fun h => hnot (h.symm ▸ Submodule.zero_mem _)
  refine ⟨⟨w,hw⟩,?_⟩
  intro u hu
  by_contra hne
  have hmu : input d η u ≠ 0 := by
    intro h
    apply hne
    apply hyperplaneInput_injective η hn
    rw [map_zero]
    exact Subtype.ext (d.alpha_injective (h.trans (map_zero _).symm))
  have hw' : w ∈ conductor d.toCoefficients.gamma.range (d.toCoefficients.alphaOn c.F) := by
    rw [hf];exact hw
  have hmem : input d η u ∈ d.toCoefficients.alphaOn c.F := by
    rw [hf]
    exact ⟨_,(hyperplaneInput η u).property,rfl⟩
  rcases point_or_two d c w hw' hw0 _ hmem hmu hu with hp'|h2
  · rw [hf] at hp'
    have hgt : 2 < finrank K (M*D) := by rw [he];decide
    exact hnot (Submodule.mem_span_singleton.mpr
      (point_unique hd hgt (b.test_mem_conductor η hn h1) hw hp hp'))
  ·   obtain ⟨p,s,q,t,hp1,hq1,_,hdis,_⟩ := h2
      have p1 := hp1.point η hn h1
      have q1 := hq1.point η hn h1
      obtain ⟨k,hk⟩ := point_unique hd (show 2 < finrank K (M*D) by rw [he];decide)
        (p1.mem_conductor ⟨_,rfl⟩) (q1.mem_conductor ⟨_,rfl⟩) p1 q1
      obtain ⟨i,hi⟩ := Function.ne_iff.mp q1.1
      exact Set.disjoint_left.mp hdis (fun hz => hi ((congrFun hk i).symm.trans
        (by rw [Pi.smul_apply,hz,smul_zero];rfl))) hi

theorem free_all_columns (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (w : firstD d η) (hw : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (θ : ProfileCol K) (hθ : θ ≠ 0) (u : ProfileCol K)
    (hzero : ∀ i, w.val i ≠ 0 → u ⬝ᵥ (d.U i *ᵥ θ) = 0) : u = 0 := by
  have hz : d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η u) = 0 := by
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro T
    have h := d.physicalContraction_weighted_reconstruction η hn w u θ T
    have he : (∑ i, (w.val i * d.toCoefficients.alpha (vecMulVec θ u) i) •
      d.toCoefficients.physicalContraction η i T) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : w.val i = 0
      · rw [hi,zero_mul,zero_smul]
      have hα : d.toCoefficients.alpha (vecMulVec θ u) i = 0 :=
        (d.toCoefficients.alpha_hyperplaneInput_apply θ u i).trans (hzero i hi)
      rw [hα,mul_zero,zero_smul]
    rw [he] at h
    rw [Matrix.mul_zero,trace_zero]
    exact (smul_eq_zero.mp h.symm).resolve_right hθ
  apply hw
  exact (d.gamma_conductorMatrix _ w (hyperplaneInput η u)).symm.trans
    ((congrArg d.toCoefficients.gamma hz).trans (map_zero _))

#print axioms free_word
#print axioms free_all_columns
end R21.Joint
