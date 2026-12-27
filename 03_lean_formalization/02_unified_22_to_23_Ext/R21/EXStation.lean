import R21.EXSupport
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable abbrev allQ (d : Full K) (η : Col K) :=
  d.toCoefficients.physicalContractionSpan η Set.univ

namespace Defect
variable (p : Defect d η)
include p

theorem small : finrank K (allQ d η) ≤ 20 := by
  let g := decode d η
  have hp : (1 : ℕ) ≤ finrank K g.ker := by
    have hle : K ∙ p.k ≤ g.ker := by rw [Submodule.span_singleton_le_iff_mem];exact p.hk
    exact (finrank_span_singleton p.kn).ge.trans (Submodule.finrank_mono hle)
  have hl : allQ d η ≤ g.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [show g = Fintype.linearCombination K (d.toCoefficients.physicalContraction η) from rfl,
      Fintype.range_linearCombination]
    exact Submodule.subset_span ⟨i.val,rfl⟩
  have ht := Frame.dim_parts K (Word K) (Box K →ₗ[K] Col K) g
  have he : finrank K (Word K) = 21 := by simp [Word]
  have hxx : finrank K g.range + 1 ≤ 21 :=
    (Nat.add_le_add le_rfl hp).trans (ht.le.trans he.le)
  exact (Submodule.finrank_mono hl).trans (show finrank K g.range ≤ 20 by omega)

theorem single : finrank K (response d η) = 1 := by
  have he := p.five.dimE
  have hl := (twenty d η p.five.good he).2.1
  have hu := paid_defect d η p.five.good.1
  change 9 + 2 * finrank K (E d η) + finrank K (response d η) ≤ finrank K (allQ d η) at hu
  have hd : finrank K (E d η) = 5 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans he
  have hh := p.small
  change 0 < finrank K (response d η) at hl
  omega

theorem can_freeze (C : Box K) (q : Col K) (hq : q ∉ K ∙ η)
    (hc : separableMap matrixTracePairing q C ∈ allQ d η) :
    ∀ T ∈ L d η, trace (T*C) = 0 := by
  let F := w72Constrain (E d η) η (separableMap matrixTracePairing q C)
  have hm : F ∈ response d η := Submodule.mem_map_of_mem hc
  have hn : F = 0 := by
    by_contra hf
    have h2 := (twenty d η p.five.good p.five.dimE).2.2 p.small F hm hf
    let u := (K ∙ η).mkQ q
    have hu : u ≠ 0 := by
      unfold u
      intro hh
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hh
      exact hq hh
    have hs : F.range ≤ K ∙ u := by
      rintro _ ⟨X,rfl⟩
      apply Submodule.mem_span_singleton.mpr
      exact ⟨trace (X.val * C),(map_smul (K ∙ η).mkQ _ q).symm⟩
    have ht := h2.ge.trans ((Submodule.finrank_mono hs).trans (finrank_span_singleton hu).le)
    omega
  intro T ht
  have hz := DFunLike.congr_fun hn (⟨T,ht⟩ : L d η)
  change (K ∙ η).mkQ (trace (T*C) • q) = 0 at hz
  rw [map_smul,smul_eq_zero] at hz
  exact hz.resolve_right (by rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero])

theorem stationary (j : Fin 21) (hj : j ∈ p.highSet) (q : Col K)
    (hq : q ∉ K ∙ η) (hj0 : d.U j *ᵥ q = 0) :
    L d η = Submodule.span K (d.W '' (G d η)ᶜ) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro T hT
    by_contra hn
    obtain ⟨g,hg,hl⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨C,hC,_⟩ := exists_unique_trace_representation g
    apply hg
    rw [hC]
    refine p.can_freeze C q hq ?_ T hT
    have he : separableMap matrixTracePairing q C = decode d q (d.toCoefficients.gamma C) := by
      apply LinearMap.ext
      intro X
      exact (Frame.realize_C C q X).symm
    rw [he,Fintype.linearCombination_apply]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ G d η
    · obtain ⟨a,ha⟩ := p.proportional j hj q hj0 i hi
      have hh : d.toCoefficients.physicalContraction q i =
          a • d.toCoefficients.physicalContraction η i := by
        apply LinearMap.ext
        intro X
        simp only [LinearMap.smul_apply,Coefficients.physicalContraction_apply,ha,mulVec_smul]
      rw [hh]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i,Set.mem_univ i⟩,rfl⟩))
    · have h0 : d.toCoefficients.gamma C i = 0 :=
        (hC _).symm.trans (hl (Submodule.subset_span ⟨i,hi,rfl⟩))
      rw [h0,zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨i,hi,rfl⟩
    exact out_mem ⟨i,hi⟩

end Defect
end R21.W
