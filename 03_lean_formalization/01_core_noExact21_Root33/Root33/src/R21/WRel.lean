import R21.WCross
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

abbrev Full (K : Type*) [Field K] := ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21)
abbrev Col (K : Type*) := Fin 3 → K
abbrev Word (K : Type*) := Fin 21 → K

noncomputable abbrev M (d : Full K) (η : Col K) :=
  d.toCoefficients.alphaOn (coordinateHyperplane η)
noncomputable abbrev D (d : Full K) (η : Col K) :=
  conductor d.toCoefficients.gamma.range (M d η)
noncomputable abbrev Rel (d : Full K) (η : Col K) :=
  (Fintype.linearCombination K (d.toCoefficients.physicalContraction η)).ker

structure Five (d : Full K) (η : Col K) : Prop where
  good : Good d η
  one : (1 : Word K) ∈ M d η
  dimD : finrank K (D d η) = 3
  dimE : finrank K (M d η * D d η) = 5

variable {d : Full K} {η : Col K}

theorem Five.oneRel (h : Five d η) : finrank K (Rel d η) ≤ 1 := by
  have hw := (twenty d η h.good h.dimE).1
  let f := Fintype.linearCombination K (d.toCoefficients.physicalContraction η)
  have hl : d.toCoefficients.physicalContractionSpan η Set.univ ≤ f.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [show f = Fintype.linearCombination K (d.toCoefficients.physicalContraction η) from rfl,
      Fintype.range_linearCombination]
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have hu := hw.trans (Submodule.finrank_mono hl)
  have hn := f.finrank_range_add_finrank_ker
  have hf : finrank K (Word K) = 21 := by simp [Word]
  change finrank K f.range + finrank K (Rel d η) = finrank K (Word K) at hn
  omega

theorem Five.rel_zero (h : Five d η) {k w : Word K}
    (hk : k ∈ Rel d η) (hw : w ∈ Rel d η) (j : Fin 21)
    (hj : k j ≠ 0) (hz : w j = 0) : w = 0 := by
  have hn : k ≠ 0 := fun e => hj (congrFun e j)
  have hl : Submodule.span K {k} ≤ Rel d η := by rwa [Submodule.span_singleton_le_iff_mem]
  have he : Submodule.span K {k} = Rel d η := Submodule.eq_of_le_of_finrank_eq hl
    (le_antisymm (Submodule.finrank_mono hl) (by rw [finrank_span_singleton hn];exact h.oneRel))
  rw [← he] at hw
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : a = 0 := (mul_eq_zero.mp hz).resolve_right hj
  rw [ha,zero_smul]

theorem Five.relation (h : Five d η) (b c : D d η) (u v y : Col K)
    (he : d.toCoefficients.alpha (vecMulVec η u) * b.val =
      d.toCoefficients.alpha (vecMulVec η v) * c.val) :
    b.val * d.toCoefficients.alpha (vecMulVec y u) -
      c.val * d.toCoefficients.alpha (vecMulVec y v) ∈ Rel d η := by
  let F := coordinateHyperplane η
  have hc : d.conductorMatrix F b (hyperplaneInput η u) =
      d.conductorMatrix F c (hyperplaneInput η v) := by
    apply d.gamma_injective
    rw [gamma_conductorMatrix,gamma_conductorMatrix]
    exact he
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  apply LinearMap.ext
  intro N
  simp only [Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply,Pi.mul_apply]
  rw [d.physicalContraction_weighted_reconstruction η h.good.1 b u y N,
    d.physicalContraction_weighted_reconstruction η h.good.1 c v y N,hc]

theorem read_exists (hη : η ≠ 0) {m : Word K} (hm : m ∈ M d η) :
    ∃ u : Col K, d.toCoefficients.alpha (vecMulVec η u) = m := by
  obtain ⟨A,hA,rfl⟩ := Submodule.mem_map.mp hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hη ⟨A,hA⟩
  exact ⟨u,congrArg d.toCoefficients.alpha (congrArg Subtype.val hu)⟩

theorem read_mem (d : Full K) (η u : Col K) :
    d.toCoefficients.alpha (vecMulVec η u) ∈ M d η :=
  ⟨_,(hyperplaneInput η u).property,rfl⟩

end R21.W
