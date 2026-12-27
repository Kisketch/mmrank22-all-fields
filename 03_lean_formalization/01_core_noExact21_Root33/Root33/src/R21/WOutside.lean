import R21.WSix
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable abbrev L (d : Full K) (η : Col K) := traceComplement (E d η)
abbrev Out (d : Full K) (η : Col K) := ↥((G d η)ᶜ : Set (Fin 21))

def Vanish (d : Full K) (η : Col K) : Prop :=
  ∀ i ∈ G d η, ∀ T ∈ L d η, ∀ y : Col K, d.toCoefficients.physicalContraction y i T = 0

theorem Five.dimL (h : Five d η) : finrank K (L d η) = 4 := by
  have hd : finrank K (E d η) = 5 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  have hdu := Subspace.finrank_add_finrank_dualCoannihilator_eq (E d η |>.map matrixTracePairing)
  rw [← (Submodule.equivMapOfInjective matrixTracePairing matrixTracePairing_injective (E d η)).finrank_eq]
    at hdu
  change finrank K (E d η) + finrank K (L d η) = finrank K (Box K) at hdu
  have h9 : finrank K (Box K) = 9 := by simp [Box,Module.finrank_matrix]
  omega

theorem out_mem (j : Out d η) : d.W j.val ∈ L d η := by
  apply (mem_traceComplement _ _).mpr
  intro C hC
  exact (Coefficients.mem_supportedTests _ _ _).mp (active_le d η hC) j.val j.property

theorem Vanish.rebuild (h : Vanish d η) (T : Box K) (ht : T ∈ L d η) (p q : Fin 3) :
    ∑ j : Out d η, (d.V j.val * T * d.U j.val) p q • d.W j.val =
      (1 : Box K) p q • T := by
  let e (l : Fin 3) : Col K := Pi.single l 1
  have hr := d.physicalContraction_reconstruction (e q) T (e p)
  have he : e p ⬝ᵥ e q = (1 : Box K) p q := by
    simp [e,Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [he] at hr
  rw [← hr]
  symm
  apply Finset.sum_congr_set ((G d η)ᶜ : Set (Fin 21))
  · intro i hi
    simp only [Coefficients.physicalContraction_apply,e,single_dotProduct,one_mul,
      mulVec_mulVec,Matrix.mulVec_single_one]
    rfl
  · intro i hi
    have hm : i ∈ G d η := by simpa using hi
    rw [h i hm T ht,dotProduct_zero,zero_smul]

theorem Vanish.span (h : Vanish d η) :
    L d η = Submodule.span K (Set.range (fun j : Out d η => d.W j.val)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro T hT
    have he := h.rebuild T hT 0 0
    rw [Matrix.one_apply_eq,one_smul] at he
    rw [← he]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · rintro _ ⟨j,rfl⟩
    exact out_mem j

theorem Vanish.blocks (h : Vanish d η) :
    Blocks (fun j : Out d η => d.U j.val) (fun j => d.V j.val) (fun j => d.W j.val) := by
  intro a p q T
  have ht : T ∈ L d η := by
    rw [h.span,← Fintype.range_linearCombination]
    exact ⟨a,rfl⟩
  rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_smul,Finset.sum_sub_distrib]
  rw [h.rebuild T ht,sub_eq_zero]
  change _ = _ • Fintype.linearCombination K (fun j : Out d η => d.W j.val) a
  rw [Fintype.linearCombination_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul,mul_comm]

theorem Five.fifteen [IsAlgClosed K] (h : Five d η) (hv : Vanish d η) :
    (G d η).ncard = 15 := by
  have hs := hv.blocks.six (fun j => (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl j.val).2.2)
    (by rw [← hv.span,h.dimL])
  change 6 ≤ Fintype.card ↥((G d η)ᶜ : Set (Fin 21)) at hs
  rw [Set.fintypeCard_eq_ncard] at hs
  have hh := (G d η).ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
  have hl := h.lower
  omega

end R21.W
