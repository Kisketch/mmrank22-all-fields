import R21.WOpen
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
noncomputable abbrev E (d : Full K) (η : Col K) :=
  conductorPhysicalSpace d.toCoefficients.gamma (M d η)

theorem active_le (d : Full K) (η : Col K) :
    E d η ≤ d.toCoefficients.supportedTests (G d η) := by
  intro C hC
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  have hz : M d η * D d η ≤ (LinearMap.proj i : Word K →ₗ[K] K).ker := by
    apply Submodule.mul_le.mpr
    intro m _ b hb
    have hbi : b i = 0 := by by_contra hn;exact hi ⟨b,hb,hn⟩
    change m i * b i = 0
    rw [hbi,mul_zero]
  exact hz hC

theorem read_supported (d : Full K) (η : Col K) (J : Set (Fin 21))
    (hp : ∀ i ∈ J, ∃ r, vecMulVec (d.U i *ᵥ η) r = d.U i)
    (C : Box K) (hC : C ∈ d.toCoefficients.supportedTests J) (y : Col K) :
    separableMap matrixTracePairing y C ∈ d.toCoefficients.physicalContractionSpan η J := by
  have he : separableMap matrixTracePairing y C =
      ∑ i, d.toCoefficients.gamma C i • d.toCoefficients.physicalContraction y i := by
    ext N q
    have h := congrArg (fun X : Box K => trace (X * C))
      (d.physicalContraction_reconstruction y N (Pi.single q 1))
    simpa [separableMap_apply,Coefficients.gamma,traceCoordinates,
      Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,mul_comm] using h.symm
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ J
  · obtain ⟨r,hr⟩ := hp i hi
    have hcol : d.U i *ᵥ y = (r ⬝ᵥ y) • (d.U i *ᵥ η) := by
      have he := congrArg (fun A : Box K => A *ᵥ y) hr
      simpa only [vecMulVec_mulVec,op_smul_eq_smul] using he.symm
    have hc : d.toCoefficients.physicalContraction y i =
        (r ⬝ᵥ y) • d.toCoefficients.physicalContraction η i := by
      apply LinearMap.ext
      intro T
      simp only [LinearMap.smul_apply,Coefficients.physicalContraction_apply,hcol,mulVec_smul]
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  · rw [(Coefficients.mem_supportedTests _ _ _).mp hC i hi,zero_smul]
    exact Submodule.zero_mem _

theorem fixed (h : Five d η)
    (hp : ∀ i ∈ G d η, ∃ r, vecMulVec (d.U i *ᵥ η) r = d.U i) :
    E d η = d.toCoefficients.supportedTests (G d η) := by
  let J := G d η
  let S := d.toCoefficients.supportedTests J
  let T := d.toCoefficients.physicalContractionSpan η J
  let b := (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 3)).domRestrict S
  have hin : Function.Injective b := fun _ _ he => Subtype.ext (matrixTracePairing_injective he)
  have hs (v : S) (x : Col K) : separableMap b x v ∈ T :=
    read_supported d η J hp v.val v.property x
  have ht := finrank_le_of_separable_maps_and_line b hin ⊤ T η h.good.1
    (fun v => hs v η) (fun v _ => hs v)
  rw [finrank_top,Fintype.card_fin] at ht
  have hu : finrank K T ≤ J.ncard := d.toCoefficients.finrank_physicalContractionSpan_le η J
  have hv : J.ncard ≤ 17 := by
    refine pure_count d J ?_
    intro i hi
    obtain ⟨r,hr⟩ := hp i hi
    rw [← hr]
    exact Matrix.rank_vecMulVec_le _ _
  have he : finrank K (E d η) = 5 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  have hl := active_le d η
  refine Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl) ?_)
  change finrank K S ≤ finrank K (E d η)
  omega

end R21.W
