import R21.WDefect
set_option autoImplicit false
set_option maxHeartbeats 800000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K I : Type*} [Field K] [Fintype I]
private abbrev T3 (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev P3 (K : Type*) := Fin 3 → K

def Good (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : P3 K) : Prop :=
  η ≠ 0 ∧
  (∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
    ∀ b ∈ alg.toCoefficients.beta.range, a * b = 0 → a = 0 ∨ b = 0) ∧
  (∀ i, 2 ≤ finrank K ((alg.V i).vecMulLinear.domRestrict (coordinateHyperplane η)).range ∨
    Disjoint ((alg.V i).mulVecLin.range) (Submodule.span K {η}))

theorem common_bound (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : P3 K) (hg : Good alg η) (E : Submodule K (T3 K))
    (L : Submodule K (traceComplement E))
    (h : ∀ f ∈ (alg.toCoefficients.physicalContractionSpan η Set.univ).map (w72Constrain E η),
      L ≤ f.ker) : finrank K L ≤ 2 := by
  by_contra! hn
  let H := traceComplement E
  refine no_scalar_three alg η hg.1 hg.2.1 hg.2.2 (L.map H.subtype)
    (by rw [Submodule.finrank_map_subtype_eq];exact hn) ?_
  intro T hT i
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hT
  have hi : alg.toCoefficients.physicalContraction η i ∈
      alg.toCoefficients.physicalContractionSpan η Set.univ :=
    Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩
  have hz := LinearMap.mem_ker.mp (h _ (Submodule.mem_map_of_mem hi) hx)
  change (Submodule.span K {η}).mkQ (alg.toCoefficients.physicalContraction η i x.val) = 0 at hz
  rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz

theorem twenty (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : P3 K) (hg : Good alg η)
    (he : finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 5) :
    let E := conductorPhysicalSpace alg.toCoefficients.gamma
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))
    let W := alg.toCoefficients.physicalContractionSpan η Set.univ
    let R := W.map (w72Constrain E η)
    20 ≤ finrank K W ∧ 0 < finrank K R ∧
      (finrank K W ≤ 20 → ∀ f ∈ R, f ≠ 0 → finrank K f.range = 2) := by
  intro E W R
  have hd : finrank K E = 5 := (finrank_conductorPhysicalSpace _ alg.gamma_injective _).trans he
  have hL : finrank K (traceComplement E) = 4 := by
    have hdu := Subspace.finrank_add_finrank_dualCoannihilator_eq (E.map matrixTracePairing)
    rw [← (Submodule.equivMapOfInjective matrixTracePairing matrixTracePairing_injective E).finrank_eq]
      at hdu
    change finrank K E + finrank K (traceComplement E) = finrank K (T3 K) at hdu
    simp only [T3,Module.finrank_matrix,finrank_self,Fintype.card_fin,Nat.mul_one] at hdu
    omega
  have hpaid : 9 + 2 * finrank K E + finrank K R ≤ finrank K W := paid_defect alg η hg.1
  have hr : 0 < finrank K R := by
    by_contra! hzero
    have hb : R = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hu := common_bound alg η hg E ⊤ (by
      intro f hf
      change f ∈ R at hf
      rw [hb,Submodule.mem_bot] at hf
      rw [hf,LinearMap.ker_zero])
    rw [finrank_top] at hu
    omega
  refine ⟨by omega,hr,?_⟩
  intro hw f hf hn
  have hs : Submodule.span K {f} = R :=
    Submodule.eq_of_le_of_finrank_eq (by rw [Submodule.span_singleton_le_iff_mem];exact hf)
      (by rw [finrank_span_singleton hn];omega)
  have hk := common_bound alg η hg E f.ker (by
    intro g hgm
    change g ∈ R at hgm
    rw [← hs] at hgm
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hgm
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.smul_apply,LinearMap.mem_ker.mp hx,smul_zero])
  have hq := Submodule.finrank_quotient_add_finrank (Submodule.span K {η})
  rw [finrank_span_singleton hg.1] at hq
  have h3 : finrank K (P3 K) = 3 := by simp [P3]
  have h5 := Submodule.finrank_le f.range
  have h6 := f.finrank_range_add_finrank_ker
  have hupper : finrank K f.range ≤ 2 := h5.trans (show finrank K ((P3 K) ⧸ Submodule.span K {η}) ≤ 2 by omega)
  omega

end R21.W
