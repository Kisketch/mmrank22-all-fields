import Cap.W64Thm595DoublePlane

set_option autoImplicit false




namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section H2ForcesAdjacentPlane

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

private lemma trace_mul_vecMulVec_h2_w64 {P Q : Type*} [Fintype P] [Fintype Q]
    (M : Matrix P Q K) (y : Q → K) (x : P → K) :
    trace (M * vecMulVec y x) = x ⬝ᵥ (M *ᵥ y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Over **arbitrary `[Field K]`** (`plane_support_bound.md` L58), if a `9`-label `2`-D column
    plane `G` has `finrank (supportedTests G) = 3` and `finrank (supportedTestImage G) = 2`,
    then every `i ∈ G` satisfies `alg.V i ∈ matricesInto (supportedTestImage G)` (and
    `alg.V i *ᵥ z₁ = 0` for `z₁ ∈ (supportedTestImage G)ᗮ`). -/
theorem nine_plane_h2_forces_adjacent_plane
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2) (G : Set I)
    (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hG9 : G.ncard = 9)
    (hT3 : finrank K (alg.toCoefficients.supportedTests G) = 3)
    (hH2 : finrank K (alg.toCoefficients.supportedTestImage G) = 2) :
    let Z0star : Submodule K (Fin 3 → K) := alg.toCoefficients.supportedTestImage G
    (∀ i ∈ G, alg.V i ∈ matricesInto (S := Fin 3) Z0star) ∧
      ∃ z₁ : Fin 3 → K, z₁ ≠ 0 ∧ z₁ ∈ coordinateOrthogonal Z0star ∧
        (∀ C ∈ alg.toCoefficients.supportedTests G, C *ᵥ z₁ = 0) ∧
        (∀ i ∈ G, alg.V i *ᵥ z₁ = 0) := by
  classical
  let T_G := alg.toCoefficients.supportedTests G
  let Z0star := alg.toCoefficients.supportedTestImage G
  have hO1 : finrank K (coordinateOrthogonal Z0star) = 1 := by
    rw [finrank_coordinateOrthogonal, Fintype.card_fin, hH2]
  obtain ⟨z₁, hz₁_mem, hz₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show coordinateOrthogonal Z0star ≠ ⊥ from fun hb => by rw [hb, finrank_bot] at hO1; omega)
  have hZ_kill_T : ∀ C ∈ T_G, C *ᵥ z₁ = 0 := fun C hC => by
    ext r
    have hmem : Pi.single r (1 : K) ᵥ* C ∈ Z0star :=
      le_iSup (fun D : T_G => D.val.vecMulLinear.range) ⟨C, hC⟩ ⟨Pi.single r (1 : K), rfl⟩
    have hd : (Pi.single r (1 : K) ᵥ* C) ⬝ᵥ z₁ = 0 := hz₁_mem _ hmem
    have h1 : (Pi.single r (1 : K) ᵥ* C) ⬝ᵥ z₁ = (C *ᵥ z₁) r := by
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_mul, Finset.mul_sum]
    rw [← h1]; exact hd
  have hV_mul_z₁ : ∀ i ∈ G, alg.V i *ᵥ z₁ = 0 := by
    intro i₀ hi₀
    by_contra hnz
    obtain ⟨E, L, R, hE, hTE, _, htrace, _⟩ := exists_rectangular_test_chart_rank T_G F Z0star 2 2 hF hH2
      (fun C hC => alg.supportedTests_columns F G hG ⟨C, hC⟩)
      (fun C hC => (mem_matricesInto Z0star C).mpr (le_iSup (fun D : T_G => D.val.vecMulLinear.range) ⟨C, hC⟩))
    let T : Submodule K (Matrix (Fin 2) (Fin 2) K) := T_G.comap E
    have hT_dim3 : finrank K T = 3 := by
      rw [finrank_comap_of_injective_of_le_range E hE T_G hTE]; exact hT3
    let a : G → Matrix (Fin 2) (Fin 3) K →ₗ[K] K := fun i =>
      (LinearMap.proj i.1).comp (alg.toCoefficients.beta.comp (mulLeftLinearMap (Fin 3) K R))
    let b : G → Matrix (Fin 3) (Fin 2) K →ₗ[K] K := fun i =>
      (LinearMap.proj i.1).comp (alg.toCoefficients.alpha.comp (mulRightLinearMap (Fin 3) K L))
    let c : G → Matrix (Fin 2) (Fin 2) K →ₗ[K] K := fun i =>
      (LinearMap.proj i.1).comp (alg.toCoefficients.gamma.comp E)
    have hform : ∀ C ∈ T, ∀ A B, trace (C * (A * B)) = ∑ i : G, (a i A * b i B) * c i C := by
      intro C hC A B
      have hz := (Coefficients.mem_supportedTests _ _ _).mp hC
      have hh := alg.trace_identity (B * L) (R * A) (E C)
      have ht := htrace C (A * B).transpose
      rw [Matrix.transpose_transpose] at ht
      have hleft : trace (E C * (R * A) * (B * L)) = trace (C * (A * B)) := by
        simpa only [Matrix.mul_assoc] using ht
      rw [← hleft, hh]
      have h0_not : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ G),
          (trace (alg.U i * (B * L)) * trace (alg.V i * (R * A))) * trace (alg.W i * E C)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hc0 : trace (alg.W i * E C) = 0 := hz i (Finset.mem_filter.mp hi).2
          rw [hc0, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ G), h0_not, add_zero]
      exact (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by
          change (trace (alg.V i.1 * (R * A)) * trace (alg.U i.1 * (B * L))) *
            trace (alg.W i.1 * E C) = _
          ring)).symm
    obtain ⟨y, hy⟩ := exists_dotProduct_eq_one (alg.V i₀ *ᵥ z₁) hnz
    let u : G → K := fun i => trace (alg.V i.1 * vecMulVec z₁ y)
    have hui0 : u ⟨i₀, hi₀⟩ = 1 := by
      change trace (alg.V i₀ * vecMulVec z₁ y) = 1
      rw [trace_mul_vecMulVec_h2_w64]; exact hy
    have hrel0 : ∀ C ∈ T, ∀ B : Matrix (Fin 3) (Fin 2) K,
        (∑ i : G, u i * (b i B * c i C)) = 0 := fun C hC B => by
      have hEC : E C ∈ T_G := hC
      have h0 := alg.trace_identity (B * L) (vecMulVec z₁ y) (E C)
      have hlhs0 : trace (E C * vecMulVec z₁ y * (B * L)) = 0 := by
        have hm : E C * vecMulVec z₁ y = 0 := by
          ext r s; simp only [Matrix.mul_apply, vecMulVec, Matrix.of_apply, Matrix.zero_apply]
          calc ∑ k : Fin 3, (E C) r k * (z₁ k * y s) = (∑ k : Fin 3, (E C) r k * z₁ k) * y s := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = (E C *ᵥ z₁) r * y s := rfl
            _ = 0 := by rw [hZ_kill_T (E C) hEC, Pi.zero_apply, zero_mul]
        rw [hm, Matrix.zero_mul, Matrix.trace_zero]
      rw [hlhs0] at h0
      have hz := (Coefficients.mem_supportedTests _ _ _).mp hEC
      have h0_not : (∑ i ∈ Finset.univ.filter (fun i : I => i ∉ G),
          trace (alg.U i * (B * L)) * trace (alg.V i * vecMulVec z₁ y) * trace (alg.W i * E C)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hc0 : trace (alg.W i * E C) = 0 := hz i (Finset.mem_filter.mp hi).2
          rw [hc0, mul_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i ∈ G), h0_not, add_zero] at h0
      have h_eq : (∑ i : G, u i * (b i B * c i C)) =
          ∑ x ∈ Finset.univ.filter (fun i : I => i ∈ G),
            trace (alg.U x * (B * L)) * trace (alg.V x * vecMulVec z₁ y) * trace (alg.W x * E C) :=
        Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
          fun i _ => by
            change u i * (trace (alg.U i.1 * (B * L)) * trace (alg.W i.1 * E C)) =
              trace (alg.U i.1 * (B * L)) * u i * trace (alg.W i.1 * E C)
            ring
      exact h_eq.trans h0.symm
    let ig₀ : G := ⟨i₀, hi₀⟩
    let G' := {i : G // i ≠ ig₀}
    let a' : G' → Matrix (Fin 2) (Fin 3) K →ₗ[K] K := fun i => a i.1 - u i.1 • a ig₀
    have hform' : ∀ C ∈ T, ∀ A B, trace (C * (A * B)) = ∑ i : G', (a' i A * b i.1 B) * c i.1 C := by
      intro C hC A B
      rw [hform C hC A B, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ig₀)]
      have hsub : b ig₀ B * c ig₀ C = -∑ i : G', u i.1 * (b i.1 B * c i.1 C) := by
        have hr := hrel0 C hC B
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ig₀), hui0, one_mul] at hr
        rw [eq_neg_of_add_eq_zero_left hr]; congr 1
        exact (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ => rfl).symm
      have hrw : (a ig₀ A * b ig₀ B) * c ig₀ C = a ig₀ A * (b ig₀ B * c ig₀ C) := by ring
      rw [hrw, hsub, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ => rfl : (∑ i : G', (a i.1 A * b i.1 B) * c i.1 C) = _),
        add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a']; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    have h9 : 3 * Fintype.card (Fin 3) ≤ Fintype.card G' :=
      partial_twoByTwo_lower T hT_dim3 a' (fun i => b i.1) (fun i C => c i.1 C) hform'
    have hcard_G : Fintype.card G = 9 := by rw [Set.fintypeCard_eq_ncard, hG9]
    have hcard_G' : Fintype.card G' = 8 := by
      have hsp := Fintype.card_subtype_compl (fun i : G => i = ig₀)
      have hu : Fintype.card {x : G // x = ig₀} = 1 := Fintype.card_unique
      rw [hcard_G, hu] at hsp; exact hsp
    rw [Fintype.card_fin, hcard_G'] at h9; omega
  refine ⟨fun i hi => ?_, z₁, hz₁_ne, hz₁_mem, hZ_kill_T, hV_mul_z₁⟩
  rw [mem_matricesInto]
  have hdbl : Z0star = coordinateOrthogonal (coordinateOrthogonal Z0star) :=
    Submodule.eq_of_le_of_finrank_eq
      (fun v hv w hw => by change w ⬝ᵥ v = 0; rw [dotProduct_comm]; exact hw v hv)
      (by rw [finrank_coordinateOrthogonal, finrank_coordinateOrthogonal, Fintype.card_fin, hH2])
  rintro _ ⟨y, rfl⟩
  change (alg.V i).vecMulLinear y ∈ Z0star
  rw [hdbl]; intro w hw
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hO1 hz₁_mem hz₁_ne] at hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h1 : (alg.V i).vecMulLinear y ⬝ᵥ z₁ = y ⬝ᵥ (alg.V i *ᵥ z₁) := by
    simp [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change (r • z₁) ⬝ᵥ (alg.V i).vecMulLinear y = 0
  rw [smul_dotProduct, dotProduct_comm z₁, h1, hV_mul_z₁ i hi, dotProduct_zero, smul_zero]

end H2ForcesAdjacentPlane

end MMRank.ExactAlgorithm
