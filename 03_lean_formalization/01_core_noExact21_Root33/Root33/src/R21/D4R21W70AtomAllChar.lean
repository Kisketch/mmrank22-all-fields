
import R21.D4R21W70AllCharR2
import R21.ActualTwoLabelSection
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private abbrev Vec (K : Type*) := Fin 3 → K

/-- At d=e=1 the first conductor supplies an actual nonzero point word. -/
theorem w70_point_word_of_dim_one {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hd : finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 1)
    (he : finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 1) :
    ∃ C : Mat K, IsPointWord (alg.toCoefficients.alphaOn (coordinateHyperplane η))
      (alg.toCoefficients.gamma C) := by
  classical
  let M := alg.toCoefficients.alphaOn (coordinateHyperplane η)
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
  change finrank K D = 1 at hd
  change finrank K (M*D) = 1 at he
  have hDle : D ≤ M*D := le_mul_of_one_mem _ _ h1
  have hDeq : M*D = D := (Submodule.eq_of_le_of_finrank_eq hDle (hd.trans he.symm)).symm
  have hDne : D ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hd
    omega
  obtain ⟨d,hdm,hdne⟩ := D.ne_bot_iff.mp hDne
  obtain ⟨C,hC⟩ := conductor_le_of_one_mem _ _ h1 hdm
  have hDspan := eq_span_singleton_of_mem_of_finrank_eq_one hd hdm hdne
  refine ⟨C, ?_⟩
  change IsPointWord M (alg.toCoefficients.gamma C)
  rw [hC]
  refine ⟨hdne, ?_⟩
  intro m hm
  have hh := Submodule.mul_mem_mul hm hdm
  rw [hDeq, hDspan] at hh
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
  exact ⟨c,hc.symm⟩

/-- Actual point-word test and reciprocal second-conductor law force
    s B_z(a)=0 whenever a annihilates the first atom column p. -/
theorem w70_atom_s_kills {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (C : Mat K)
    (hp : IsPointWord (alg.toCoefficients.alphaOn (coordinateHyperplane η))
      (alg.toCoefficients.gamma C))
    (p s : Vec K) (hp0 : p ≠ 0)
    (hC : C = vecMulVec p s)
    (hU : ∀ i, alg.toCoefficients.gamma C i ≠ 0 → alg.U i *ᵥ η = p) :
    ∀ a : Vec K, a ⬝ᵥ p = 0 →
      ∀ z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
        (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
        s ᵥ* (alg.secondConductorMatrix (coordinateHyperplane η) z
          (hyperplaneInput η a)).val = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, alg.toCoefficients.gamma C i ≠ 0 := by
    simpa [funext_iff] using hp.1
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one p hp0
  let F := coordinateHyperplane η
  let d : conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn F) :=
    ⟨alg.toCoefficients.gamma C, hp.mem_conductor ⟨C,rfl⟩⟩
  have hc₀ : alg.conductorMatrix F d (hyperplaneInput η u) = C := by
    rw [alg.conductorMatrix_eq_smul_of_pointWord F C hp i hi,
      Coefficients.alpha_hyperplaneInput_apply, hU i hi, hu, one_smul]
  intro a ha z
  have hcA : alg.conductorMatrix F d (hyperplaneInput η a) = 0 := by
    rw [alg.conductorMatrix_eq_smul_of_pointWord F C hp i hi,
      Coefficients.alpha_hyperplaneInput_apply, hU i hi, ha, zero_smul]
  have hh := alg.two_conductor_annihilation F d z (hyperplaneInput η a)
    (hyperplaneInput η u) hcA
  rw [hc₀, hC, vecMulVec_mul] at hh
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hp0
  funext q
  have hzero := congrArg (fun M : Mat K => M j q) hh
  change p j * (s ᵥ* (alg.secondConductorMatrix F z (hyperplaneInput η a)).val) q = 0 at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hj

/-- Equality of the two kernels on E_K, if its actual Gamma budget is three
    and Xi actually reads all of the three-dimensional physical space. -/
theorem w70_Xi_ker_restrict_le_Gamma_ker
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (hK : finrank K (alg.w70K η) = 5)
    (hXi : Function.Surjective ((w70Xi K).domRestrict (alg.w70E η))) :
    ∀ C ∈ alg.w70E η, w70Xi K C = 0 → alg.w70Gamma η C = 0 := by
  let E := alg.w70E η
  let Γ := alg.w70Gamma η
  let G := Γ.domRestrict E
  let X := (w70Xi K).domRestrict E
  have hBud := alg.w70Gamma_on_E_budget η hη
  rw [hK,hl] at hBud
  have hG : finrank K G.range ≤ 3 := by
    change finrank K (Γ.domRestrict E).range ≤ 3
    rw [LinearMap.range_domRestrict]
    change finrank K (E.map Γ) + 3 * (9-5) + 6 ≤ 21 at hBud
    omega
  have hX : finrank K X.range = 3 := by
    rw [LinearMap.range_eq_top.mpr hXi, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hle : G.ker ≤ X.ker := by
    intro C hC
    apply LinearMap.mem_ker.mpr
    exact LinearMap.mem_ker.mp
      ((alg.w70Gamma_ker_le_Xi_ker η hη)
        (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hC)))
  have hGdim := G.finrank_range_add_finrank_ker
  have hXdim := X.finrank_range_add_finrank_ker
  rw [hX] at hXdim
  have hKle : finrank K G.ker ≤ finrank K X.ker := Submodule.finrank_mono hle
  have hKeq : G.ker = X.ker := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  intro C hC hzero
  have hx : (⟨C,hC⟩ : E) ∈ X.ker := LinearMap.mem_ker.mpr hzero
  rw [← hKeq] at hx
  exact LinearMap.mem_ker.mp hx

/-- Concrete simple tensor v ⊗ s ⊗ a in the Gamma coordinates. -/
def w70TensorWord {K : Type*} [Field K] (a v s : Vec K) : Fin 3 → Mat K :=
  fun j => a j • vecMulVec v s

theorem w70TensorWord_mem_E
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (a v s : Vec K)
    (hKill : ∀ z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
        s ᵥ* (alg.secondConductorMatrix (coordinateHyperplane η) z
          (hyperplaneInput η a)).val = 0) :
    w70TensorWord a v s ∈ alg.w70E η := by
  classical
  intro p
  change (fun j => (w70TensorWord a v s j).row p) ∈
    ⨅ z : conductor (alg.toCoefficients.betaInto (coordinateHyperplane η))
      (alg.toCoefficients.alphaOn (coordinateHyperplane η)),
      (alg.w70Contract η z).ker
  apply (Submodule.mem_iInf _).mpr
  intro z
  apply LinearMap.mem_ker.mpr
  let B (j : Fin 3) := (alg.secondConductorMatrix (coordinateHyperplane η) z
    (hyperplaneInput η (Pi.single j 1))).val
  let L := (alg.hyperplaneSecondConductorFamily η z).flip s
  have hLj (j : Fin 3) : s ᵥ* B j = L (Pi.single j 1) := by
    simp [L,B,hyperplaneSecondConductorFamily, secondConductorLinearFamily_apply]
  have hLa : L a = 0 := by
    simpa [L,hyperplaneSecondConductorFamily,secondConductorLinearFamily_apply] using hKill z
  have hrow (j : Fin 3) : (w70TensorWord a v s j).row p =
      (v p * a j) • s := by
    funext q
    simp [w70TensorWord, Matrix.row, vecMulVec_apply, mul_comm, mul_left_comm]
  change ∑ j, ((w70TensorWord a v s j).row p) ᵥ* B j = 0
  calc
    _ = v p • ∑ j, a j • L (Pi.single j 1) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hrow,smul_vecMul,hLj,smul_smul]
    _ = v p • L a := by
      have hsum : ∑ j, a j • Pi.single j (1 : K) = a := by
        ext j
        simp [Pi.single_apply]
      congr 1
      simp_rw [← map_smul L]
      rw [← map_sum L, hsum]
    _ = 0 := by rw [hLa,smul_zero]

theorem w70Xi_tensor_word {K : Type*} [Field K] (a v s : Vec K) :
    w70Xi K (w70TensorWord a v s) = (a ⬝ᵥ v) • s := by
  funext q
  change ∑ j : Fin 3, (a j • vecMulVec v s) j q =
    (∑ j : Fin 3, a j * v j) * s q
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  change a j * (v j * s q) = (a j * v j) * s q
  ring

theorem w70Gamma_tensor_word {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (a v s : Vec K) (i : I) :
    alg.w70Gamma η (w70TensorWord a v s) i =
      (a ⬝ᵥ (alg.U i *ᵥ η)) * (s ⬝ᵥ (alg.W i *ᵥ v)) := by
  classical
  simp only [w70Gamma, gammaWordSum, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.mul_apply, w70MWord, Coefficients.alpha_hyperplaneInput_apply,
    single_dotProduct, one_mul, w70TensorWord]
  have hterm (j : Fin 3) : alg.toCoefficients.gamma (a j • vecMulVec v s) i =
      a j * (s ⬝ᵥ (alg.W i *ᵥ v)) := by
    simp [Coefficients.gamma, traceCoordinates, Matrix.mul_smul, trace_smul,
      mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  simp_rw [hterm]
  simp only [dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- Any actual point word in the first conductor contradicts `dim w70K = 5`
    and surjectivity of `w70Xi` on `w70E` at length 21 (W70 Sec. 4, P0-free). -/
theorem w70_point_word_contradiction
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (C : Mat K)
    (hp : IsPointWord (alg.toCoefficients.alphaOn (coordinateHyperplane η))
      (alg.toCoefficients.gamma C))
    (hK : finrank K (alg.w70K η) = 5)
    (hXi : Function.Surjective ((w70Xi K).domRestrict (alg.w70E η))) :
    False := by
  classical
  obtain ⟨p,s,hp0,hs0,hC,hU⟩ := alg.pointWord_test_factors η hη h1 C hp
  let F := coordinateHyperplane p
  have hFdim : finrank K F = 2 := by
    have hh := finrank_coordinateHyperplane_add_one p hp0
    simp only [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  let b := Module.finBasisOfFinrankEq K F hFdim
  let a₀ : Vec K := (b 0).val
  let a₁ : Vec K := (b 1).val
  have ha₀ : a₀ ⬝ᵥ p = 0 := by
    rw [dotProduct_comm]
    exact (b 0).property
  have ha₁ : a₁ ⬝ᵥ p = 0 := by
    rw [dotProduct_comm]
    exact (b 1).property
  have hli : LinearIndependent K ![a₀,a₁] := by
    have hh := b.linearIndependent.map' F.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have heq : ![a₀,a₁] = F.subtype ∘ b := by funext i; fin_cases i <;> rfl
    rwa [heq]
  obtain ⟨v₀,v₁,h00,h01,h10,h11⟩ := MMRank.two_independent_dual_rows a₀ a₁ hli
  let E := alg.w70E η
  let Γ := alg.w70Gamma η
  let X := w70Xi K
  let C00 := w70TensorWord a₀ v₀ s
  let C01 := w70TensorWord a₀ v₁ s
  let C10 := w70TensorWord a₁ v₀ s
  let C11 := w70TensorWord a₁ v₁ s
  have hKill := alg.w70_atom_s_kills η C hp p s hp0 hC hU
  have hE00 : C00 ∈ E := alg.w70TensorWord_mem_E η a₀ v₀ s (hKill a₀ ha₀)
  have hE01 : C01 ∈ E := alg.w70TensorWord_mem_E η a₀ v₁ s (hKill a₀ ha₀)
  have hE10 : C10 ∈ E := alg.w70TensorWord_mem_E η a₁ v₀ s (hKill a₁ ha₁)
  have hE11 : C11 ∈ E := alg.w70TensorWord_mem_E η a₁ v₁ s (hKill a₁ ha₁)
  have hX00 : X C00 = s := by
    change w70Xi K (w70TensorWord a₀ v₀ s) = s
    rw [w70Xi_tensor_word,dotProduct_comm,h00,one_smul]
  have hX01 : X C01 = 0 := by
    change w70Xi K (w70TensorWord a₀ v₁ s) = 0
    rw [w70Xi_tensor_word,dotProduct_comm,h10,zero_smul]
  have hX10 : X C10 = 0 := by
    change w70Xi K (w70TensorWord a₁ v₀ s) = 0
    rw [w70Xi_tensor_word,dotProduct_comm,h01,zero_smul]
  have hX11 : X C11 = s := by
    change w70Xi K (w70TensorWord a₁ v₁ s) = s
    rw [w70Xi_tensor_word,dotProduct_comm,h11,one_smul]
  have hKer := alg.w70_Xi_ker_restrict_le_Gamma_ker η hη hl hK hXi
  have hG01 : Γ C01 = 0 := hKer _ hE01 hX01
  have hG10 : Γ C10 = 0 := hKer _ hE10 hX10
  have hdiag : Γ C00 = Γ C11 := by
    have hh := hKer (C00-C11) (E.sub_mem hE00 hE11) (by
      change X (C00-C11) = 0
      rw [map_sub,hX00,hX11,sub_self])
    change Γ (C00-C11) = 0 at hh
    rw [map_sub] at hh
    exact sub_eq_zero.mp hh
  have hG00 : Γ C00 = 0 := by
    funext i
    have hminor : Γ C00 i * Γ C11 i = Γ C01 i * Γ C10 i := by
      change alg.w70Gamma η (w70TensorWord a₀ v₀ s) i *
        alg.w70Gamma η (w70TensorWord a₁ v₁ s) i =
          alg.w70Gamma η (w70TensorWord a₀ v₁ s) i *
            alg.w70Gamma η (w70TensorWord a₁ v₀ s) i
      simp only [w70Gamma_tensor_word]
      ring
    rw [← hdiag,hG01,hG10] at hminor
    simp only [Pi.zero_apply,mul_zero] at hminor
    exact (mul_eq_zero.mp hminor).elim id id
  have hh := alg.w70Gamma_ker_le_Xi_ker η hη
    (LinearMap.mem_ker.mpr hG00)
  have hzero : X C00 = 0 := LinearMap.mem_ker.mp hh
  exact hs0 (hX00.symm.trans hzero)


/-- Backwards-compatible `d = e = 1` specialization of `w70_point_word_contradiction`. -/
theorem w70_dim_one_atom_contradiction
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hd : finrank K (conductor alg.toCoefficients.gamma.range
      (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 1)
    (he : finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) *
      conductor alg.toCoefficients.gamma.range
        (alg.toCoefficients.alphaOn (coordinateHyperplane η))) = 1)
    (hK : finrank K (alg.w70K η) = 5)
    (hXi : Function.Surjective ((w70Xi K).domRestrict (alg.w70E η))) :
    False := by
  obtain ⟨C, hp⟩ := alg.w70_point_word_of_dim_one η h1 hd he
  exact alg.w70_point_word_contradiction η hη hl h1 C hp hK hXi

end MMRank.ExactAlgorithm
