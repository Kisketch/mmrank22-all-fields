import MMRank.SeparableSecondConductorProduct
import MMRank.PointWordPhysical
import R21.ConductorDimensions21
import R21.SquareDifferentialLength21
set_option autoImplicit false


set_option autoImplicit false


open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm

private abbrev W70Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev W70Vec (K : Type*) := Fin 3 → K

/-- The actual exchange of the two three-dimensional indices in a family of
    second-conductor reads. The two words need not yet be a basis. -/
noncomputable def w70Phi {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (z : Fin 2 → conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) :
    (Fin 2 → W70Vec K) →ₗ[K] (W70Vec K →ₗ[K] W70Vec K) where
  toFun s := ∑ j, (alg.hyperplaneSecondConductorFamily η (z j)).flip (s j)
  map_add' := by intro s t; simp [Finset.sum_add_distrib]
  map_smul' := by intro a s; simp [Finset.smul_sum]

theorem w70Phi_apply {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (z : Fin 2 → conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)))
    (s : Fin 2 → W70Vec K) (a : W70Vec K) :
    alg.w70Phi η z s a = ∑ j, s j ᵥ*
      (alg.secondConductorMatrix (coordinateHyperplane η) (z j) (hyperplaneInput η a)).val := by
  simp [w70Phi, hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply]

/-- In the kernel of the actual gamma·Z multiplication, every physical row
    maps to zero through the exchanged-index family. -/
theorem w70_gammaZ_kernel_rows {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (z : Fin 2 → conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)))
    (C : Fin 2 → W70Mat K)
    (hC : alg.gammaWordSum (fun j => (z j).val) C = 0) (p : Fin 3) :
    alg.w70Phi η z (fun j => (C j).row p) = 0 := by
  classical
  apply LinearMap.ext
  intro a
  rw [LinearMap.zero_apply, w70Phi_apply]
  let B j := (alg.secondConductorMatrix (coordinateHyperplane η) (z j)
    (hyperplaneInput η a)).val
  have hprod : ∑ j, C j * B j = 0 := by
    apply alg.sum_mul_eq_zero_of_sum_beta_mul_gamma_eq_zero
    change ∑ j, alg.toCoefficients.gamma (C j) * (z j).val = 0 at hC
    simp_rw [show ∀ j, alg.toCoefficients.beta (B j) =
      alg.toCoefficients.alpha (hyperplaneInput η a).val * (z j).val
      from fun _ => alg.beta_secondConductorMatrix _ _ _, mul_assoc,
      mul_comm ((z _).val)]
    rw [← Finset.mul_sum, hC, mul_zero]
  funext q
  have hh := congrArg (fun T : W70Mat K => T p q) hprod
  simpa [B, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMul, Matrix.row,
    dotProduct, Finset.sum_apply] using hh

set_option maxHeartbeats 1000000 in
/-- Sec. 2: the actual coefficient product N Z pays for three copies of
    the rank of the exchanged-index family. -/
theorem w70_phi_rank_bound {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (z : Fin 2 → conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) :
    3 * finrank K (alg.w70Phi η z).range ≤ finrank K
      (alg.toCoefficients.gamma.range * conductor
        (alg.toCoefficients.betaInto (coordinateHyperplane η))
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))) := by
  classical
  let Z := conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))
  let N := alg.toCoefficients.gamma.range
  let Γ := alg.gammaWordSum (fun j => (z j).val)
  let φ := alg.w70Phi η z
  let rows : Γ.ker →ₗ[K] (Fin 3 → φ.ker) :=
    { toFun C p := ⟨fun j => (C.val j).row p,
        LinearMap.mem_ker.mpr (alg.w70_gammaZ_kernel_rows η z C.val
          (LinearMap.mem_ker.mp C.property) p)⟩
      map_add' := by intro C D; funext p; apply Subtype.ext; funext j s; rfl
      map_smul' := by intro t C; funext p; apply Subtype.ext; funext j s; rfl }
  have hRows : Function.Injective rows := by
    intro C D h
    apply Subtype.ext
    funext j
    ext p s
    exact congrArg (fun w : Fin 3 → φ.ker => ((w p).val j) s) h
  have hKer : finrank K Γ.ker ≤ 3 * finrank K φ.ker := by
    have hh := LinearMap.finrank_le_finrank_of_injective hRows
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      smul_eq_mul] using hh
  have hΓdim := Γ.finrank_range_add_finrank_ker
  have hφdim := φ.finrank_range_add_finrank_ker
  have hΓdom : finrank K (Fin 2 → W70Mat K) = 18 := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix]
  have hφdom : finrank K (Fin 2 → W70Vec K) = 6 := by
    simp [Module.finrank_pi_fintype, Module.finrank_pi]
  change finrank K Γ.range + finrank K Γ.ker = finrank K (Fin 2 → W70Mat K) at hΓdim
  change finrank K φ.range + finrank K φ.ker = finrank K (Fin 2 → W70Vec K) at hφdim
  rw [hΓdom] at hΓdim
  rw [hφdom] at hφdim
  have hsub : Γ.range ≤ N * Z := by
    rintro _ ⟨C,rfl⟩
    change ∑ j, alg.toCoefficients.gamma (C j) * (z j).val ∈ N * Z
    apply Submodule.sum_mem
    intro j _
    exact Submodule.mul_mem_mul ⟨C j,rfl⟩ (z j).property
  have hDim := Submodule.finrank_mono hsub
  change 3 * finrank K φ.range ≤ finrank K (N * Z)
  omega

/-- Actual support-square fullness implies that NZ has at most 15
    dimensions at length 21 (orthogonality and the six independent
    square words suffice here). -/
theorem w70_NZ_le_fifteen {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hl : Fintype.card I = 21)
    (hZ : conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F) ≠ ⊥) :
    finrank K (alg.toCoefficients.gamma.range * conductor
      (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F)) ≤ 15 := by
  classical
  let M := alg.toCoefficients.alphaOn h.F
  let Z := conductor (alg.toCoefficients.betaInto h.F) M
  let N := alg.toCoefficients.gamma.range
  obtain ⟨z, hz, hz0⟩ := Z.ne_bot_iff.mp hZ
  let rest := SquareDifferentialRankBridge.labelRestrict
    (Subtype.val : ↥(SquareDifferentialGenericFull.conductorSupport z) → I) (K := K)
  have hsq : finrank K (M.map rest * M.map rest) = 6 := hsquare z hz hz0
  have hmul : M.map rest * M.map rest ≤ (M * M).map rest := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩
    exact ⟨m*n, Submodule.mul_mem_mul hm hn, rfl⟩
  have hdim := (Submodule.finrank_mono hmul).trans (Submodule.finrank_map_le rest (M*M))
  change finrank K (M.map rest * M.map rest) ≤ finrank K (M * M) at hdim
  rw [hsq] at hdim
  have horth : M * M ≤ coordinateOrthogonal (Z * N) :=
    alg.second_conductor_product_orthogonal_square h.F
  have hh := Submodule.finrank_mono horth
  rw [finrank_coordinateOrthogonal, hl, mul_comm Z N] at hh
  change finrank K (M * M) ≤ 21 - finrank K (N * Z) at hh
  change finrank K (N * Z) ≤ 15
  omega

/-- Immediate Sec. 2 consequence, valid for any two actual second-conductor
    words. Choosing a basis when dim Z=2 gives the required exchanged-index
    rank upper bound. -/
theorem w70_phi_rank_le_five {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W70Vec K) (h : alg.NormalizedHyperplaneCore) (hF : h.F = coordinateHyperplane η)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hl : Fintype.card I = 21)
    (hZ : conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F) ≠ ⊥)
    (z : Fin 2 → conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) :
    finrank K (alg.w70Phi η z).range ≤ 5 := by
  have hNZ := alg.w70_NZ_le_fifteen h hsquare hl hZ
  rw [hF] at hNZ
  have hφ := alg.w70_phi_rank_bound η z
  omega

/-- The three actual first read basis words at the observation. -/
noncomputable def w70MWord {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (j : Fin 3) : I → K :=
  alg.toCoefficients.alpha (hyperplaneInput η (Pi.single j 1)).val

/-- The real coefficient map Gamma of Sec. 3.2, with one output test for each
    actual first read basis vector. -/
noncomputable def w70Gamma {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    (Fin 3 → W70Mat K) →ₗ[K] (I → K) :=
  alg.gammaWordSum (alg.w70MWord η)

/-- The Xi contraction is the sum of the corresponding rows of the output
    tests, and depends on the physical output rather than the conductor. -/
def w70Xi (K : Type*) [Field K] : (Fin 3 → W70Mat K) →ₗ[K] W70Vec K where
  toFun C := ∑ j, (C j).row j
  map_add' := by intro C D; ext s; simp [Matrix.row, Finset.sum_add_distrib]
  map_smul' := by intro a C; ext s; simp [Matrix.row, Finset.smul_sum, Finset.mul_sum]

/-- W70 Eq. (3) derived directly from the real Brent identity, for every B.
    No restriction Bη=0 enters this read. -/
theorem w70_Xi_read {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (C : Fin 3 → W70Mat K) (B : W70Mat K) :
    ∑ i, alg.toCoefficients.beta B i * (alg.w70Gamma η C) i =
      w70Xi K C ⬝ᵥ (B *ᵥ η) := by
  classical
  have hterm (j : Fin 3) :
      (C j).row j ⬝ᵥ (B *ᵥ η) =
        ∑ i, alg.toCoefficients.beta B i *
          (alg.toCoefficients.gamma (C j) i * alg.w70MWord η j i) := by
    have hleft : trace (C j * B * (hyperplaneInput η (Pi.single j 1)).val) =
        (C j).row j ⬝ᵥ (B *ᵥ η) := by
      rw [hyperplaneInput_val, mul_vecMulVec, trace_vecMulVec, dotProduct_single, mul_one,
        ← Matrix.mulVec_mulVec]
      rfl
    rw [← hleft, alg.trace_identity]
    apply Finset.sum_congr rfl
    intro i _
    change trace (alg.U i * (hyperplaneInput η (Pi.single j 1)).val) *
        trace (alg.V i * B) * trace (alg.W i * C j) =
      trace (alg.V i * B) *
        (trace (alg.W i * C j) * trace (alg.U i * (hyperplaneInput η (Pi.single j 1)).val))
    ring
  simp only [w70Gamma, gammaWordSum, w70Xi, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.sum_apply, Pi.mul_apply]
  change (∑ i, alg.toCoefficients.beta B i *
      ∑ j, alg.toCoefficients.gamma (C j) i * alg.w70MWord η j i) =
        (∑ j, (C j).row j) ⬝ᵥ (B *ᵥ η)
  rw [sum_dotProduct]
  simp_rw [Finset.mul_sum, hterm]
  rw [Finset.sum_comm]

end MMRank.ExactAlgorithm


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators

/-- The actual all-input read implies kernel inclusion in Xi, rather than only
    on the restricted second input. -/
theorem w70Gamma_ker_le_Xi_ker {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W70Vec K) (hη : η ≠ 0) :
    (alg.w70Gamma η).ker ≤ (w70Xi K).ker := by
  classical
  intro C hC
  apply LinearMap.mem_ker.mpr
  have hΓ : alg.w70Gamma η C = 0 := LinearMap.mem_ker.mp hC
  obtain ⟨l, hl⟩ := exists_dotProduct_eq_one η hη
  funext j
  have hread := alg.w70_Xi_read η C (vecMulVec (Pi.single j 1) l)
  rw [hΓ] at hread
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, vecMulVec_mulVec,
    hl, one_smul, dotProduct_single, mul_one] at hread
  simpa using hread.symm

/-- The physical beta contraction of a coefficient matrix with a specified
    actual second-conductor word; each row corresponds to one basis read. -/
noncomputable def w70Contract {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) :
    (Fin 3 → W70Vec K) →ₗ[K] W70Vec K where
  toFun σ := ∑ j, σ j ᵥ*
    (alg.secondConductorMatrix (coordinateHyperplane η) z
      (hyperplaneInput η (Pi.single j 1))).val
  map_add' := by intro σ τ; simp [add_vecMul, Finset.sum_add_distrib]
  map_smul' := by intro c σ; simp [smul_vecMul, Finset.smul_sum]

/-- This is the actual common kernel K of all second-conductor contractions
    on the nine-dimensional coefficient space. -/
noncomputable def w70K {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    Submodule K (Fin 3 → W70Vec K) :=
  ⨅ z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
    (alg.w70Contract η z).ker

/-- Each row of an actual Gamma-kernel relation lies in the common contraction
    kernel. Derived by multiplying the word relation by z and applying exactness. -/
theorem w70Gamma_kernel_rows {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K)
    (C : Fin 3 → W70Mat K) (hC : alg.w70Gamma η C = 0) (p : Fin 3) :
    (fun j => (C j).row p) ∈ alg.w70K η := by
  classical
  change (fun j => (C j).row p) ∈ ⨅ z : conductor
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
    (alg.w70Contract η z).ker
  apply (Submodule.mem_iInf _).mpr
  intro z
  apply LinearMap.mem_ker.mpr
  let B j := (alg.secondConductorMatrix (coordinateHyperplane η) z
    (hyperplaneInput η (Pi.single j 1))).val
  have hprod : ∑ j, C j * B j = 0 := by
    apply alg.sum_mul_eq_zero_of_sum_beta_mul_gamma_eq_zero
    change ∑ j, alg.toCoefficients.gamma (C j) * alg.w70MWord η j = 0 at hC
    calc
      (∑ j, alg.toCoefficients.beta (B j) * alg.toCoefficients.gamma (C j)) =
          ∑ j, z.val * (alg.toCoefficients.gamma (C j) * alg.w70MWord η j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show alg.toCoefficients.beta (B j) = alg.w70MWord η j * z.val
          from alg.beta_secondConductorMatrix _ _ _]
        ring
      _ = 0 := by rw [← Finset.mul_sum, hC, mul_zero]
  funext q
  have hh := congrArg (fun M : W70Mat K => M p q) hprod
  simpa [w70Contract, B, Matrix.sum_apply, Matrix.mul_apply, Matrix.vecMul,
    Matrix.row, dotProduct, Finset.sum_apply] using hh

/-- E_K in actual Gamma coordinates. Each physical row is a nine-coordinate
    element of the actual K; this is the concrete tensor product P ⊗ K. -/
noncomputable def w70E {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    Submodule K (Fin 3 → W70Mat K) where
  carrier := {C | ∀ p, (fun j => (C j).row p) ∈ alg.w70K η}
  zero_mem' := fun p => (alg.w70K η).zero_mem
  add_mem' := fun hC hD p => (alg.w70K η).add_mem (hC p) (hD p)
  smul_mem' := fun t {C} hC p => (alg.w70K η).smul_mem t (hC p)

theorem w70Gamma_ker_le_E {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    (alg.w70Gamma η).ker ≤ alg.w70E η := by
  intro C hC
  change ∀ p, (fun j => (C j).row p) ∈ alg.w70K η
  intro p
  exact alg.w70Gamma_kernel_rows η C (LinearMap.mem_ker.mp hC) p

noncomputable def w70E_equiv {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    alg.w70E η ≃ₗ[K] (Fin 3 → alg.w70K η) where
  toFun C p := ⟨fun j => (C.val j).row p, by
    have hC : ∀ q, (fun j => (C.val j).row q) ∈ alg.w70K η := C.property
    exact hC p⟩
  invFun σ := ⟨fun j p s => (σ p).val j s, by
    change ∀ p, (σ p).val ∈ alg.w70K η
    intro p
    exact (σ p).property⟩
  left_inv := by intro C; apply Subtype.ext; funext j; ext p s; rfl
  right_inv := by intro σ; funext p; apply Subtype.ext; funext j s; rfl
  map_add' := by intro C D; funext p; apply Subtype.ext; funext j s; rfl
  map_smul' := by intro t C; funext p; apply Subtype.ext; funext j s; rfl

theorem w70E_dim {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    finrank K (alg.w70E η) = 3 * finrank K (alg.w70K η) := by
  calc
    _ = finrank K (Fin 3 → alg.w70K η) := (alg.w70E_equiv η).finrank_eq
    _ = _ := by simp [Module.finrank_pi_fintype, mul_comm]

theorem w70Gamma_range_le_MN {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : W70Vec K) :
    (alg.w70Gamma η).range ≤ alg.toCoefficients.gamma.range *
      alg.toCoefficients.alphaOn (coordinateHyperplane η) := by
  rintro _ ⟨C,rfl⟩
  change ∑ j, alg.toCoefficients.gamma (C j) * alg.w70MWord η j ∈
    alg.toCoefficients.gamma.range * alg.toCoefficients.alphaOn (coordinateHyperplane η)
  apply Submodule.sum_mem
  intro j _
  exact Submodule.mul_mem_mul ⟨C j,rfl⟩
    ⟨(hyperplaneInput η (Pi.single j 1)).val,
      (hyperplaneInput η (Pi.single j 1)).property, rfl⟩

theorem w70Gamma_rank_le_length_sub_six {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W70Vec K) (hη : η ≠ 0) :
    finrank K (alg.w70Gamma η).range + 6 ≤ Fintype.card I := by
  let F := coordinateHyperplane η
  let M := alg.toCoefficients.alphaOn F
  let B := alg.toCoefficients.betaInto F
  let N := alg.toCoefficients.gamma.range
  have hProd : M * B ≤ coordinateOrthogonal N := alg.restricted_product_le_orthogonal F
  have hOrth : B ≤ coordinateOrthogonal (M * N) :=
    (le_coordinateOrthogonal_mul_iff M B N).mpr hProd
  have hdim := Submodule.finrank_mono hOrth
  rw [finrank_coordinateOrthogonal] at hdim
  have hB : finrank K B = 6 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    change finrank K F + 1 = Fintype.card (Fin 3) at hh
    simp only [Fintype.card_fin] at hh
    have hF : finrank K F = 2 := by omega
    change finrank K (alg.toCoefficients.betaInto F) = 6
    rw [alg.finrank_betaInto, hF, Fintype.card_fin]
  change finrank K B ≤ Fintype.card I - finrank K (M * N) at hdim
  rw [hB] at hdim
  have hΓ := Submodule.finrank_mono (alg.w70Gamma_range_le_MN η)
  change finrank K (alg.w70Gamma η).range ≤ finrank K (N * M) at hΓ
  rw [mul_comm N M] at hΓ
  omega

set_option maxHeartbeats 1000000 in
/-- The actual Sec. 3.2 budget. In particular, when dim K=5 at length 21,
    the image Gamma(E_K) has dimension at most three. -/
theorem w70Gamma_on_E_budget {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : W70Vec K) (hη : η ≠ 0) :
    finrank K ((alg.w70E η).map (alg.w70Gamma η)) +
      3 * (9 - finrank K (alg.w70K η)) + 6 ≤ Fintype.card I := by
  classical
  let Γ := alg.w70Gamma η
  let E := alg.w70E η
  let Kspace := alg.w70K η
  have hKer := alg.w70Gamma_ker_le_E η
  change Γ.ker ≤ E at hKer
  have hKerEq : finrank K (Γ.domRestrict E).ker = finrank K Γ.ker := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq E,
      Submodule.map_comap_subtype, inf_eq_right.mpr hKer]
  have hEdim := alg.w70E_dim η
  change finrank K E = 3 * finrank K Kspace at hEdim
  have hMapDim := (Γ.domRestrict E).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, hKerEq] at hMapDim
  change finrank K (E.map Γ) + finrank K Γ.ker = finrank K E at hMapDim
  have hDom : finrank K (Fin 3 → W70Mat K) = 27 := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix]
  have hΓdim := Γ.finrank_range_add_finrank_ker
  change finrank K Γ.range + finrank K Γ.ker = finrank K (Fin 3 → W70Mat K) at hΓdim
  rw [hDom] at hΓdim
  have hKup : finrank K Kspace ≤ 9 := by
    have hh := Submodule.finrank_le Kspace
    have hd : finrank K (Fin 3 → W70Vec K) = 9 := by
      simp [Module.finrank_pi_fintype, Module.finrank_pi]
    rw [hd] at hh
    exact hh
  have hBound := alg.w70Gamma_rank_le_length_sub_six η hη
  change finrank K Γ.range + 6 ≤ Fintype.card I at hBound
  change finrank K (E.map Γ) + 3 * (9 - finrank K Kspace) + 6 ≤ Fintype.card I
  omega

end MMRank.ExactAlgorithm
