import R21.WAxes
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

abbrev Duo (K : Type*) := Col K × Col K
noncomputable def pairing (K : Type*) [Field K] : Duo K →ₗ[K] Module.Dual K (Duo K) where
  toFun z := {
    toFun w := w.1 ⬝ᵥ z.1 + w.2 ⬝ᵥ z.2
    map_add' := by intros;simp [add_dotProduct];ring
    map_smul' := by intros;simp [smul_dotProduct,mul_add] }
  map_add' := by intros;apply LinearMap.ext;intro x;simp [dotProduct_add];ring
  map_smul' := by intros;apply LinearMap.ext;intro x;simp [dotProduct_smul,mul_add]

theorem pair_bijective : Function.Bijective (pairing K) := by
  have hi : Function.Injective (pairing K) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    apply Prod.ext
    · funext j
      simpa [pairing] using DFunLike.congr_fun h (Pi.single j 1,0)
    · funext j
      simpa [pairing] using DFunLike.congr_fun h (0,Pi.single j 1)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K (Duo K) = finrank K (Module.Dual K (Duo K)) from
      Subspace.dual_finrank_eq.symm)).mp hi⟩

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

noncomputable abbrev R := f.pair.range.dualAnnihilator.comap (pairing K)

theorem dimR [IsAlgClosed K] (hb : Bounds d) : finrank K f.R = 2 := by
  have he : finrank K f.R = finrank K f.pair.range.dualAnnihilator :=
    (Submodule.comap_equiv_self_of_inj_of_le pair_bijective.1
      (show f.pair.range.dualAnnihilator ≤ (pairing K).range by
        rw [LinearMap.range_eq_top.mpr pair_bijective.2];exact le_top)).finrank_eq
  have hr := f.pair.finrank_range_add_finrank_ker
  rw [f.gain,(f.dims hb).1,← f.dimK,f.two hb] at hr
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq f.pair.range
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at h
  omega

noncomputable def front : f.R →ₗ[K] Box K where
  toFun z := vecMulVec z.val.1 f.a + vecMulVec z.val.2 f.b
  map_add' := by intros;simp [add_vecMulVec,add_add_add_comm]
  map_smul' := by intros;simp [smul_vecMulVec,smul_add]
noncomputable def back : f.R →ₗ[K] Box K where
  toFun z := vecMulVec z.val.1 f.b + vecMulVec z.val.2 f.c
  map_add' := by intros;simp [add_vecMulVec,add_add_add_comm]
  map_smul' := by intros;simp [smul_vecMulVec,smul_add]

theorem flagged (z : f.R) (v : Word K) (hv : v ∈ f.S₁) :
    f.row v ⬝ᵥ z.val.1 + f.row (v*f.t) ⬝ᵥ z.val.2 = 0 :=
  (Submodule.mem_dualAnnihilator _).mp z.property _ ⟨⟨v,hv⟩,rfl⟩

theorem front_mem [IsAlgClosed K] (hb : Bounds d) (z : f.R) : f.front z ∈ L d η := by
  apply (mem_traceComplement _ _).mpr
  intro C hc
  have hC : d.toCoefficients.gamma C ∈ f.S := by rw [f.all_code hb];exact hc
  simp only [front,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_mul,trace_add]
  rw [f.read_a,f.read_b _ _ hC]
  exact f.flagged z _ (stay hC)

theorem back_mem [IsAlgClosed K] (hb : Bounds d) (z : f.R) : f.back z ∈ L d η := by
  apply (mem_traceComplement _ _).mpr
  intro C hc
  have hC : d.toCoefficients.gamma C ∈ f.S := by rw [f.all_code hb];exact hc
  simp only [back,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_mul,trace_add]
  rw [f.read_b _ _ hC,f.read_c _ _ hC]
  exact f.flagged z _ (shift hC)

theorem axis_zero [IsAlgClosed K] (hb : Bounds d) (z : f.R) (hz : z.val.2 = 0) : z = 0 := by
  have ha := f.front_mem hb z
  have hb' := f.back_mem hb z
  simp [front,back,hz] at ha hb'
  exact Subtype.ext (Prod.ext (f.no_band z.val.1 ha hb') hz)
end Frame
end R21.W
