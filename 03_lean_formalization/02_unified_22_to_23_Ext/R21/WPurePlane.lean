import R21.WOneEnd
set_option autoImplicit false
set_option maxHeartbeats 450000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

noncomputable abbrev response (d : Full K) (η : Col K) :=
  (d.toCoefficients.physicalContractionSpan η Set.univ).map (w72Constrain (E d η) η)

theorem Five.resp (h : Five d η) : finrank K (response d η) ≤ 2 := by
  have hh := w72_quotient_defect_budget d η h.good.1
  change 9 + 2 * finrank K (E d η) + finrank K (response d η) ≤ 21 at hh
  have he : finrank K (E d η) = 5 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  omega

theorem dot_dual (l : Col K →ₗ[K] K) :
    ∃ z : Col K, ∀ v, l v = z ⬝ᵥ v := by
  let z := fun i => l (Pi.single i 1)
  refine ⟨z,?_⟩
  intro v
  have he : (∑ i, v i • (Pi.single i 1 : Col K)) = v := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  calc l v = l (∑ i, v i • (Pi.single i 1 : Col K)) := congrArg l he.symm
       _ = z ⬝ᵥ v := by simp [map_sum,z,dotProduct,mul_comm]

theorem Five.full_test (h : Five d η) (s u : Col K) (hs : s ≠ 0) (hu : u ≠ 0)
    (ht : vecMulVec s u ∈ L d η) (F : (Col K ⧸ K ∙ η) →ₗ[K] K)
    (hf : ∀ R : response d η, F (R.val ⟨vecMulVec s u,ht⟩) = 0) : F = 0 := by
  let π := (K ∙ η).mkQ
  obtain ⟨z,hz⟩ := dot_dual (F.comp π)
  have hn (i : Fin 21) : z ⬝ᵥ (d.toCoefficients.physicalContraction η i (vecMulVec s u)) = 0 := by
    have hi : d.toCoefficients.physicalContraction η i ∈
        d.toCoefficients.physicalContractionSpan η Set.univ :=
      Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩
    rw [← hz]
    exact hf ⟨_,Submodule.mem_map_of_mem hi⟩
  have hprod : d.toCoefficients.alpha (vecMulVec η u) *
      d.toCoefficients.beta (vecMulVec s z) = 0 := by
    funext i
    exact (d.toCoefficients.physicalContraction_rankOne η i s u z).symm.trans (hn i)
  have hne : d.toCoefficients.alpha (vecMulVec η u) ≠ 0 :=
    fun he => vecMulVec_ne_zero h.good.1 hu (d.alpha_injective (he.trans (map_zero _).symm))
  have hb := (h.good.2.1 _ (read_mem d η u) _ ⟨vecMulVec s z,rfl⟩ hprod).resolve_left hne
  have h0 : z = 0 := by
    by_contra hz'
    exact vecMulVec_ne_zero hs hz' (d.beta_injective (hb.trans (map_zero _).symm))
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (K ∙ η).mkQ_surjective x
  exact (hz v).trans (by rw [h0,zero_dotProduct];rfl)

private theorem low_duals (k Q R H : Type*) [Field k] [IsAlgClosed k]
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q]
    [AddCommGroup R] [Module k R] [FiniteDimensional k R]
    [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    (hq : finrank k Q = 2) (hr : finrank k R ≤ 2)
    (b : Module.Dual k Q →ₗ[k] H →ₗ[k] Module.Dual k R)
    (hn : ∀ t u, b t u = 0 → t = 0 ∨ u = 0) : finrank k H ≤ 1 := by
  by_contra! hl
  letI : Nontrivial H := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank k H)
  obtain ⟨u,hu⟩ := exists_ne (0 : H)
  have hi : Function.Injective (b.flip u) := (injective_iff_map_eq_zero _).mpr
    (fun t ht => (hn t u ht).resolve_right hu)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  have heq := le_antisymm he (by rw [Subspace.dual_finrank_eq,Subspace.dual_finrank_eq,hq];exact hr)
  letI : Nontrivial (Module.Dual k Q) :=
    Module.nontrivial_of_finrank_pos (show 0 < finrank k (Module.Dual k Q) by rw [Subspace.dual_finrank_eq,hq];decide)
  exact hl.not_ge (finrank_right_le_one_of_nonsingular_bilinear heq b hn)

theorem Five.no_pure_plane [IsAlgClosed K] (h : Five d η) (s : Col K) (hs : s ≠ 0)
    (H : Submodule K (Col K)) (ht : ∀ u ∈ H, vecMulVec s u ∈ L d η) :
    finrank K H ≤ 1 := by
  by_contra! hlarge
  let Q := Col K ⧸ K ∙ η
  let R := response d η
  let g : H →ₗ[K] L d η :=
    ((vecMulVecBilin K K s).domRestrict H).codRestrict _ (fun u => ht u.val u.property)
  let b : Module.Dual K Q →ₗ[K] H →ₗ[K] Module.Dual K R := {
    toFun l := {
      toFun u := {
        toFun a := l (a.val (g u))
        map_add' := by intros;simp
        map_smul' := by intros;simp }
      map_add' := by intros;ext;simp
      map_smul' := by intros;ext;simp }
    map_add' := by intros;ext;rfl
    map_smul' := by intros;ext;rfl }
  have hn (t : Module.Dual K Q) (u : H) (hz : b t u = 0) : t = 0 ∨ u = 0 := by
    by_cases hu : u = 0
    · exact Or.inr hu
    exact Or.inl (h.full_test s u.val hs (fun he => hu (Subtype.ext he))
      (ht u.val u.property) t (fun a => DFunLike.congr_fun hz a))
  have hq : finrank K (Module.Dual K Q) = 2 := by
    rw [Subspace.dual_finrank_eq]
    have hh := Submodule.finrank_quotient_add_finrank (K ∙ η)
    rw [finrank_span_singleton h.good.1] at hh
    have h3 : finrank K (Col K) = 3 := by simp [Col]
    change finrank K Q + 1 = finrank K (Col K) at hh
    omega
  have hd : finrank K Q = 2 := by rw [← Subspace.dual_finrank_eq];exact hq
  exact hlarge.not_ge (low_duals K Q R H hd h.resp b hn)

end R21.W
