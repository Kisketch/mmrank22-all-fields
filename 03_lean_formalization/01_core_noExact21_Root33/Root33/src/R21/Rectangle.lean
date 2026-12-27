import R21.BandAbstract
set_option autoImplicit false
set_option maxHeartbeats 600000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem full_sand (d : Alg21 K) (η : ProfileCol K)
    (h : finrank K (sand d η) = 21) : LinearIndependent K (d.toCoefficients.physicalContraction η) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  have hr : sand d η ≤ Submodule.span K (Set.range (d.toCoefficients.physicalContraction η)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  exact le_antisymm ((show Fintype.card (Fin 21) ≤ finrank K (sand d η) from h.ge).trans (Submodule.finrank_mono hr))
    (finrank_range_le_card (R := K) _)

theorem vanish_of_band (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (he : (profile d η).2.1 = 4)
    (a x y : ProfileCol K) (ha : a ≠ 0) (hxy : LinearIndependent K ![x,y])
    (hx : vecMulVec x a ∈ traceComplement (envelope d η))
    (hy : vecMulVec y a ∈ traceComplement (envelope d η))
    (i : Fin 21) (hi : a ⬝ᵥ (d.U i *ᵥ η) = 0) :
    ∀ T ∈ traceComplement (envelope d η),
      d.toCoefficients.physicalContraction η i T ∈ Submodule.span K {η} := by
  have hz (z : ProfileCol K) :
      d.toCoefficients.physicalContraction η i (vecMulVec z a) ∈ Submodule.span K {η} := by
    rw [Coefficients.physicalContraction_apply,vecMulVec_mulVec,op_smul_eq_smul,hi,zero_smul,mulVec_zero]
    exact Submodule.zero_mem _
  exact (tight_band d η hn core hf he a x y ha hxy hx hy).2 _ (mem_sand d η i) (hz x) (hz y)

theorem no_rectangle (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (he : (profile d η).2.1 = 4)
    (A : Submodule K (ProfileCol K)) (ha : 2 ≤ finrank K A)
    (x y : ProfileCol K) (hxy : LinearIndependent K ![x,y])
    (hx : ∀ a ∈ A, vecMulVec x a ∈ traceComplement (envelope d η))
    (hy : ∀ a ∈ A, vecMulVec y a ∈ traceComplement (envelope d η)) : False := by
  have hex (w : ProfileCol K) : ∃ a ∈ A, a ≠ 0 ∧ a ⬝ᵥ w = 0 := by
    let f := (dotProductBilin K K w).domRestrict A
    have hker : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self];exact ha)
    obtain ⟨a,h,h0⟩ := f.ker.ne_bot_iff.mp hker
    exact ⟨a.val,a.property,fun hz => h0 (Subtype.ext hz),by rw [dotProduct_comm];exact h⟩
  have hall (Q) (hQ : Q ∈ sand d η) (T) (hT : T ∈ traceComplement (envelope d η)) :
      Q T ∈ Submodule.span K {η} := by
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨i,rfl⟩ := hQ
      obtain ⟨a,ha',ha0,hi⟩ := hex (d.U i.val *ᵥ η)
      exact vanish_of_band d η hn core hf he a x y ha0 hxy (hx a ha') (hy a ha') i.val hi T hT
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul r _ _ hh => exact Submodule.smul_mem _ r hh
  obtain ⟨a,ha',ha0,_⟩ := hex 0
  have hh := band_cost d η hn core hf a x y ha0 hxy ⊤
    (fun Q _ => ⟨hall Q.val Q.property _ (hx a ha'),hall Q.val Q.property _ (hy a ha')⟩)
  rw [finrank_top] at hh
  omega

#print axioms full_sand
#print axioms vanish_of_band
#print axioms no_rectangle
end R21.Pure
