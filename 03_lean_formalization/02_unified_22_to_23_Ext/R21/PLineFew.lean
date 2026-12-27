import R21.PLineData
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K] {d : Alg21 K} {η r : ProfileCol K}
  {w : Fin 21 → K} {J : (Mat K)ˣ}

theorem LineData.few (h : LineData d η r w J) (hg : W72Generic d η) :
    {i | w i = 0}.ncard ≤ 4 := by
  let G := {i | w i = 0}
  let Y := w72ImageSpan d G
  have hle : Y ≤ coordinateHyperplane r := by
    apply iSup_le
    rintro i _ ⟨x,rfl⟩
    obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr J.isUnit x
    have hh := congrFun (h.2.2 u) i.val
    change trace (d.V i.val * vecMulVec (J.val *ᵥ u) r) = _ * w i.val at hh
    change r ⬝ᵥ (d.V i.val *ᵥ x) = 0
    rw [mul_vecMulVec,trace_vecMulVec,hu,show w i.val = 0 from i.property,mul_zero] at hh
    rwa [dotProduct_comm]
  have hr := finrank_coordinateHyperplane_add_one r h.1
  rw [Fintype.card_fin] at hr
  have hdimF : finrank K (coordinateHyperplane r) = 2 := Nat.add_right_cancel hr
  have hdim : finrank K Y ≤ 1 := by
    by_contra! h2
    have he := Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hdimF.le.trans h2))
    apply hg.1 G
    · intro htop
      have hh := congrArg (fun L : Submodule K (ProfileCol K) => finrank K L) htop
      change finrank K Y = finrank K (⊤ : Submodule K (ProfileCol K)) at hh
      rw [he,hdimF,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
      omega
    change η ∈ Y
    rw [he]
    exact h.2.1
  have hcol (i : Fin 21) (hi : i ∈ G) (j : Fin 3) : (d.V i).col j ∈ Y := by
    apply (le_iSup (fun l : G => (d.V l.val).mulVecLin.range) ⟨i,hi⟩)
    exact ⟨Pi.single j 1, by simp⟩
  by_cases h0 : Y = ⊥
  · have hempty : G = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      apply (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl i).2.1
      ext k j
      have hz := hcol i hi j
      rw [h0,Submodule.mem_bot] at hz
      exact congrFun hz k
    change G.ncard ≤ 4
    rw [hempty];simp
  obtain ⟨p,hp,hp0⟩ := Y.ne_bot_iff.mp h0
  have he := eq_span_singleton_of_mem_of_finrank_eq_one
    (le_antisymm hdim (Submodule.one_le_finrank_iff.mpr h0)) hp hp0
  have hd : Exact21 d.U d.V d.W := d.exact_formula
  apply hd.cyclic.lineFour p hp0 G
  intro i hi
  have hv (j : Fin 3) : ∃ k : K, k • p = (d.V i).col j :=
    Submodule.mem_span_singleton.mp (he ▸ hcol i hi j)
  choose v hv' using hv
  refine ⟨v,?_⟩
  ext a b
  change p a * v b = d.V i a b
  rw [mul_comm]
  exact congrFun (hv' b) a

theorem LineData.in_perp (h : LineData d η r w J) (hn : η ≠ 0)
    (t : ProfileCol K) (ht : r ⬝ᵥ t = 0) (v : ProfileCol K) :
    d.toCoefficients.alpha (vecMulVec t v) * w ∈ coordinateOrthogonal
      (d.toCoefficients.alphaOn (coordinateHyperplane η) * d.toCoefficients.gamma.range) := by
  rw [coordinateOrthogonal_mul]
  apply MMRank.mem_conductor.mpr
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
  have he : vecMulVec η u = A := congrArg Subtype.val hu
  rintro _ ⟨C,rfl⟩
  rw [← he, mul_left_comm, ← h.2.2 u]
  change ∑ i, d.toCoefficients.gamma C i * (d.toCoefficients.alpha (vecMulVec t v) i *
      d.toCoefficients.beta (vecMulVec (J.val *ᵥ u) r) i) = 0
  simp_rw [mul_comm (d.toCoefficients.gamma C _)]
  change ∑ i, trace (d.U i * vecMulVec t v) * trace (d.V i * vecMulVec (J.val *ᵥ u) r) * trace (d.W i*C) = 0
  rw [← d.trace_identity (vecMulVec t v) (vecMulVec (J.val *ᵥ u) r) C,Matrix.mul_assoc,
    vecMulVec_mul_vecMulVec,ht]
  simp

#print axioms LineData.few
#print axioms LineData.in_perp
end R21.Flat
