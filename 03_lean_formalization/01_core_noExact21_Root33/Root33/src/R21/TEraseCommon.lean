import R21.TReducedPivot
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem erase_common [IsAlgClosed K] (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (b : PhysicalAtom d) (i : Fin 21) (hi : i ∈ b.support) :
    ∃ w : firstD d η, w.val i = 0 ∧ ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0 := by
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
  obtain ⟨v,hv,hvnot⟩ := IsConcreteLE.exists_of_lt hs
  let g := d.toCoefficients.gamma b.test
  let r := v i / g i
  let w := v - r • g
  have hg : g ∈ D := b.test_mem_conductor η hn h1
  have hw : w ∈ D := D.sub_mem hv (D.smul_mem r hg)
  have hnot : w ∉ Submodule.span K {g} := by
    intro h
    apply hvnot
    have h' := Submodule.add_mem _ h (Submodule.smul_mem _ r
      (Submodule.mem_span_singleton_self g))
    rwa [show w + r • g = v from sub_add_cancel _ _] at h'
  have hwi : w i = 0 := by
    change v i - (v i / g i) * g i = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (show g i ≠ 0 from hi)).symm
  have hw0 : w ≠ 0 := fun h => hnot (h.symm ▸ Submodule.zero_mem _)
  refine ⟨⟨w,hw⟩,hwi,?_⟩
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


#print axioms erase_common
end R21.Pole
