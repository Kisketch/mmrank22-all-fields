import R21.D4R21W70KDimensionR2
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private abbrev Vec (K : Type*) := Fin 3 → K

noncomputable def w70URowSpan {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    Submodule K (Vec K) :=
  ⨆ p : Fin 3, (alg.w70K η).map (LinearMap.proj p)

theorem w70URowSpan_le_Xi_range {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    alg.w70URowSpan η ≤ ((w70Xi K).domRestrict (alg.w70E η)).range := by
  classical
  apply iSup_le
  intro p
  rintro y ⟨σ,hσ,rfl⟩
  let C : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
    fun j r s => if r = p then σ j s else 0
  have hC : C ∈ alg.w70E η := by
    intro r
    by_cases hr : r = p
    · subst r
      have he : (fun j => (C j).row p) = σ := by
        funext j s
        simp [C,Matrix.row]
      rw [he]
      exact hσ
    · have he : (fun j => (C j).row r) = 0 := by
        funext j s
        simp [C,Matrix.row,hr]
      rw [he]
      exact Submodule.zero_mem _
  refine ⟨⟨C,hC⟩,?_⟩
  change w70Xi K C = σ p
  funext s
  change ∑ j : Fin 3, C j j s = σ p s
  simp [C,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem w70K_dim_le_three_U {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    finrank K (alg.w70K η) ≤ 3 * finrank K (alg.w70URowSpan η) := by
  let U := alg.w70URowSpan η
  let Kspace := alg.w70K η
  let rows : Kspace →ₗ[K] (Fin 3 → U) :=
    { toFun σ p := ⟨σ.val p,
        (le_iSup (fun p : Fin 3 => Kspace.map (LinearMap.proj p)) p)
          ⟨σ.val,σ.property,rfl⟩⟩
      map_add' := by intro σ τ; funext p; apply Subtype.ext; rfl
      map_smul' := by intro c σ; funext p; apply Subtype.ext; rfl }
  have hi : Function.Injective rows := by
    intro σ τ h
    apply Subtype.ext
    funext p s
    exact congrArg (fun r : Fin 3 → U => (r p).val s) h
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
    smul_eq_mul] using hh

/-- The actual reduction used in W70: if dim K=5 and Xi is not onto,
    the shared physical row span U necessarily has dimension exactly two. -/
theorem w70Xi_surj_or_U_dim_two {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (hK : finrank K (alg.w70K η) = 5) :
    Function.Surjective ((w70Xi K).domRestrict (alg.w70E η)) ∨
      finrank K (alg.w70URowSpan η) = 2 := by
  let U := alg.w70URowSpan η
  by_cases hU : U=⊤
  · left
    apply LinearMap.range_eq_top.mp
    apply top_unique
    have hh := alg.w70URowSpan_le_Xi_range η
    change U ≤ _ at hh
    rwa [hU] at hh
  · right
    have hl := alg.w70K_dim_le_three_U η
    rw [hK] at hl
    change 5 ≤ 3 * finrank K U at hl
    have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU)
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hu
    change finrank K U = 2
    omega

end MMRank.ExactAlgorithm
