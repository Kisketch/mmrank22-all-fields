import R21.WOutside
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

def PureOn (d : Full K) (η : Col K) : Prop :=
  ∀ i ∈ G d η, ∃ r, vecMulVec (d.U i *ᵥ η) r = d.U i

noncomputable abbrev activeSpan (d : Full K) (η : Col K) :=
  d.toCoefficients.physicalContractionSpan η (G d η)

noncomputable abbrev mixed (d : Full K) (η y : Col K) :=
  activeSpan d η ⊔ d.toCoefficients.physicalContractionSpan y (G d η)ᶜ

theorem mix_rank (h : finrank K (activeSpan d η) < (G d η).ncard) (y : Col K) :
    finrank K (mixed d η y) ≤ 20 := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq
    (activeSpan d η) (d.toCoefficients.physicalContractionSpan y (G d η)ᶜ)
  have ho := d.toCoefficients.finrank_physicalContractionSpan_le y (G d η)ᶜ
  have hc := (G d η).ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hc
  unfold mixed
  omega

theorem PureOn.scale (h : PureOn d η) (i : Fin 21) (hi : i ∈ G d η) (y : Col K) :
    ∃ a : K, d.toCoefficients.physicalContraction y i =
      a • d.toCoefficients.physicalContraction η i := by
  obtain ⟨r,hr⟩ := h i hi
  have hcol : d.U i *ᵥ y = (r ⬝ᵥ y) • (d.U i *ᵥ η) := by
    have he := congrArg (fun A : Box K => A *ᵥ y) hr
    simpa only [vecMulVec_mulVec,op_smul_eq_smul] using he.symm
  refine ⟨r ⬝ᵥ y,?_⟩
  apply LinearMap.ext
  intro T
  simp only [LinearMap.smul_apply,Coefficients.physicalContraction_apply,hcol,mulVec_smul]

theorem PureOn.in_mix (h : PureOn d η) (y : Col K) (i : Fin 21) :
    d.toCoefficients.physicalContraction y i ∈ mixed d η y := by
  by_cases hi : i ∈ G d η
  · obtain ⟨a,ha⟩ := h.scale i hi y
    rw [ha]
    apply Submodule.mem_sup_left
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  · apply Submodule.mem_sup_right
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

def onLine (S : Submodule K (Box K)) (y : Col K) : Submodule K (Box K →ₗ[K] Col K) where
  carrier := {f | ∀ T ∈ S, f T ∈ Submodule.span K {y}}
  zero_mem' := by intro T _;exact Submodule.zero_mem _
  add_mem' := by intro f g hf hg T ht;exact Submodule.add_mem _ (hf T ht) (hg T ht)
  smul_mem' := by intro a f hf T ht;exact Submodule.smul_mem _ a (hf T ht)

theorem Five.mix_cost (h : Five d η) (hp : PureOn d η) (y : Col K) (hy : y ≠ 0) :
    19 ≤ finrank K (mixed d η y ⊓ onLine (L d η) y : Submodule K (Box K →ₗ[K] Col K)) := by
  let Z := mixed d η y ⊓ onLine (L d η) y
  have hl : d.toCoefficients.physicalContractionSpan y Set.univ ≤ mixed d η y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hp.in_mix y i.val
  have hline (C : Box K) : separableMap matrixTracePairing y C ∈ Z := by
    refine ⟨hl (d.trace_separable_mem_physicalContractionSpan y C),?_⟩
    intro T _
    exact Submodule.mem_span_singleton.mpr ⟨trace (T * C),rfl⟩
  have hs (C : Box K) (hc : C ∈ E d η) (v : Col K) :
      separableMap matrixTracePairing v C ∈ Z := by
    refine ⟨Submodule.mem_sup_left (d.conductorPhysicalSpace_separable_mem η h.good.1 (G d η)
      (fun w hw i hi => ⟨w,hw,hi⟩) C hc v),?_⟩
    intro T ht
    have hz := (mem_traceComplement _ _).mp ht C hc
    have he : separableMap matrixTracePairing v C T = 0 := by
      funext q
      rw [separableMap_apply,matrixTracePairing_apply,hz,zero_mul]
      rfl
    rw [he]
    exact Submodule.zero_mem _
  have hb := finrank_le_of_separable_maps_and_line (K := K) (U := Box K) (V := Box K)
    (Q := Fin 3) matrixTracePairing matrixTracePairing_injective (E d η) Z y hy hline hs
  have he : finrank K (E d η) = 5 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  rw [he] at hb
  simpa [Box,Module.finrank_matrix,Z] using hb

end R21.W
