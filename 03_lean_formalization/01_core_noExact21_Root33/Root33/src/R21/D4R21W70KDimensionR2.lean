import R21.D4R21W70PhiRankBridge
import R21.D4R21W70MuRankBridge
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private abbrev Vec (K : Type*) := Fin 3 → K
private abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
private noncomputable abbrev ZSpace {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    Submodule K (I → K) :=
  conductor (R := K) (A := I → K)
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))

/-- Section 3.1: strict actual exchanged-rank inequality forces linear
    independence of the four real blocks. -/
theorem w70ActualBlocks_independent {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a*b = 0 → a=0 ∨ b=0)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hstrict : finrank K (alg.w70Phi η (fun j => z j)).range <
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η)) :
    LinearIndependent K (fun ij : Fin 2 × Fin 2 => alg.w70ActualBlocks η f z ij.1 ij.2) := by
  classical
  let B := alg.w70ActualBlocks η f z
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let C : Matrix (Fin 2) (Fin 2) K := fun a b => c (a,b)
  have hC : C ≠ 0 := by
    intro hz
    exact hi (congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A i.1 i.2) hz)
  have hrel : ∑ a : Fin 2, ∑ b : Fin 2, C a b • B a b = 0 := by
    have hc' := hc
    rw [Fintype.sum_prod_type] at hc'
    exact hc'
  have hneq := MMRank.W70.rank_partialTranspose_of_relation B C hC hrel
    (alg.w70ActualBlocks_nonzeroFamily η hη h1 hnz f z)
  change (MMRank.W70.big (MMRank.W70.partialTranspose (alg.w70ActualBlocks η f z))).rank =
     (MMRank.W70.big (alg.w70ActualBlocks η f z)).rank at hneq
  rw [alg.w70Phi_rank_eq_big_partialTranspose η f z,
    alg.w70ActualBlocks_rank_eq_MZ η hη f z] at hneq
  exact (ne_of_lt hstrict) hneq

/-- The aggregate dual block read with coefficient space indexed by (p,s). -/
noncomputable def w70Aggregate {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    (Fin 3 → Vec K) →ₗ[K] (Fin 2 × Fin 2 → K) where
  toFun σ ij := ∑ p, ∑ s, σ p s * alg.w70ActualBlocks η f z ij.1 ij.2 s p
  map_add' := by intro σ τ; ext ij; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intro c σ; ext ij; simp [Finset.mul_sum,mul_assoc]

/-- The actual four-block linear independence makes the aggregate map
    onto, by nondegeneracy of the coordinate pairing. -/
theorem w70Aggregate_surjective {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hli : LinearIndependent K (fun ij : Fin 2 × Fin 2 =>
      alg.w70ActualBlocks η f z ij.1 ij.2)) :
    Function.Surjective (alg.w70Aggregate η f z) := by
  classical
  let A := alg.w70Aggregate η f z
  apply LinearMap.range_eq_top.mp
  by_contra hNotTop
  obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hNotTop)
  obtain ⟨φ,hφ,hann⟩ := Submodule.exists_le_ker_of_notMem hy
  let c := (dotProductEquiv K (Fin 2 × Fin 2)).symm φ
  have hc (v : Fin 2 × Fin 2 → K) : c ⬝ᵥ v = φ v :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 2 × Fin 2)).apply_symm_apply φ) v
  have hrelation : ∑ ij : Fin 2 × Fin 2, c ij •
      alg.w70ActualBlocks η f z ij.1 ij.2 = 0 := by
    ext s p
    let σ : Fin 3 → Vec K := fun q => if q = p then Pi.single s 1 else 0
    have hzero := LinearMap.mem_ker.mp (hann (show A σ ∈ A.range from ⟨σ,rfl⟩))
    rw [← hc] at hzero
    have hread (ij : Fin 2 × Fin 2) : A σ ij = alg.w70ActualBlocks η f z ij.1 ij.2 s p := by
      change (∑ q, ∑ r, σ q r * alg.w70ActualBlocks η f z ij.1 ij.2 r q) = _
      dsimp only [σ]
      rw [Finset.sum_eq_single p]
      · simp [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      · intro q _ hq
        simp [hq]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    simpa [dotProduct,Matrix.sum_apply,hread] using hzero
  have hc0 := Fintype.linearIndependent_iff.mp hli c hrelation
  have hh : c = 0 := funext hc0
  exact hφ (by rw [← hc,hh,zero_dotProduct])

end MMRank.ExactAlgorithm


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators

noncomputable def w70ContractFamily {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (σ : Fin 3 → Vec K) : ZSpace alg η →ₗ[K] Vec K :=
  ∑ p, (LinearMap.applyₗ (σ p)).comp
    ((LinearMap.applyₗ (Pi.single p 1)).comp (alg.hyperplaneSecondConductorFamily η))

theorem w70ContractFamily_apply {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (σ : Fin 3 → Vec K) (z : ZSpace alg η) :
    alg.w70ContractFamily η σ z = alg.w70Contract η z σ := by
  simp [w70ContractFamily,w70Contract,hyperplaneSecondConductorFamily,
    secondConductorLinearFamily_apply]

noncomputable def w70ContractBasisValue {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : ZSpace alg η) (σ : Fin 3 → Vec K) : coordinateHyperplane η :=
  ∑ p : Fin 3, ∑ s : Fin 3, σ p s •
    alg.w70BlockValue η z (Pi.single p 1) (Pi.single s 1)

theorem w70ContractBasisValue_val {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : ZSpace alg η) (σ : Fin 3 → Vec K) :
    (alg.w70ContractBasisValue η z σ).val = alg.w70Contract η z σ := by
  classical
  rw [← alg.w70ContractFamily_apply]
  change (∑ p : Fin 3, ∑ s : Fin 3, σ p s •
    alg.w70BlockValue η z (Pi.single p 1) (Pi.single s 1)).val =
      (∑ p, (LinearMap.applyₗ (σ p)).comp
        ((LinearMap.applyₗ (Pi.single p 1)).comp (alg.hyperplaneSecondConductorFamily η))) z
  simp only [Submodule.coe_sum, Submodule.coe_smul, w70BlockValue,
    LinearMap.sum_apply, LinearMap.comp_apply]
  change (∑ p : Fin 3, ∑ s : Fin 3, σ p s •
    alg.hyperplaneSecondConductorFamily η z (Pi.single p 1) (Pi.single s 1)) =
      ∑ p : Fin 3, alg.hyperplaneSecondConductorFamily η z (Pi.single p 1) (σ p)
  apply Finset.sum_congr rfl
  intro p _
  let L := alg.hyperplaneSecondConductorFamily η z (Pi.single p 1)
  have hsum : ∑ s, σ p s • Pi.single s (1 : K) = σ p := by
    ext s
    simp [Pi.single_apply]
  calc
    _ = L (∑ s, σ p s • Pi.single s 1) := by simp [L,map_sum,map_smul]
    _ = L (σ p) := by rw [hsum]

theorem w70Aggregate_eq_contract_basis_coords
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (σ : Fin 3 → Vec K) (α j : Fin 2) :
    alg.w70Aggregate η f z σ (α,j) =
      f.repr (alg.w70ContractBasisValue η (z j) σ) α := by
  simp [w70Aggregate,w70ContractBasisValue,map_sum,map_smul,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,alg.w70ActualBlock_entry_eq]

theorem w70K_eq_aggregate_ker
    {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    alg.w70K η = (alg.w70Aggregate η f z).ker := by
  classical
  ext σ
  constructor
  · intro hK
    apply LinearMap.mem_ker.mpr
    funext ij
    have hC : alg.w70Contract η (z ij.2) σ = 0 :=
      LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hK) (z ij.2))
    have hh : alg.w70ContractBasisValue η (z ij.2) σ = 0 := by
      apply Subtype.ext
      rw [w70ContractBasisValue_val,hC]
      rfl
    rw [w70Aggregate_eq_contract_basis_coords,hh,map_zero]
    rfl
  · intro hA
    have hz0 (j : Fin 2) : alg.w70Contract η (z j) σ = 0 := by
      have hre : f.repr (alg.w70ContractBasisValue η (z j) σ) = 0 := by
        ext α
        have hh := congrFun (LinearMap.mem_ker.mp hA) (α,j)
        rw [w70Aggregate_eq_contract_basis_coords] at hh
        exact hh
      have hv : alg.w70ContractBasisValue η (z j) σ = 0 := f.repr.injective (by simpa using hre)
      rw [← w70ContractBasisValue_val, hv]
      rfl
    change σ ∈ ⨅ z : ZSpace alg η, (alg.w70Contract η z).ker
    apply (Submodule.mem_iInf _).mpr
    intro w
    apply LinearMap.mem_ker.mpr
    rw [← w70ContractFamily_apply]
    have hw := z.sum_repr w
    calc
      _ = alg.w70ContractFamily η σ (∑ j, z.repr w j • z j) := by rw [hw]
      _ = 0 := by
        rw [map_sum]
        simp_rw [map_smul,w70ContractFamily_apply,hz0,smul_zero]
        simp

theorem w70K_dim_five_of_strict_ranks {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a*b = 0 → a=0 ∨ b=0)
    (f : Module.Basis (Fin 2) K (coordinateHyperplane η))
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hstrict : finrank K (alg.w70Phi η (fun j => z j)).range <
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η)) :
    finrank K (alg.w70K η) = 5 := by
  have hli := alg.w70ActualBlocks_independent η hη h1 hnz f z hstrict
  have hsurj := alg.w70Aggregate_surjective η f z hli
  let A := alg.w70Aggregate η f z
  have heq : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hr : finrank K A.range = 4 := by
    rw [heq,finrank_top]
    simp [Module.finrank_pi]
  have hd : finrank K (Fin 3 → Vec K) = 9 := by
    simp [Module.finrank_pi_fintype,Module.finrank_pi]
  have hh := A.finrank_range_add_finrank_ker
  change finrank K A.range + finrank K A.ker = finrank K (Fin 3 → Vec K) at hh
  rw [hr,hd] at hh
  rw [alg.w70K_eq_aggregate_ker η f z]
  change finrank K A.ker = 5
  omega

end MMRank.ExactAlgorithm
