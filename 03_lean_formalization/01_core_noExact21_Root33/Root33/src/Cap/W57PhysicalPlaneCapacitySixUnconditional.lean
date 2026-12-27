import Cap.W56PlaneCapChainingAndShearClosure

set_option autoImplicit false

namespace MMRank.ExactAlgorithm

open Matrix Module
open scoped Classical BigOperators

universe uK

section ExactAlgorithmRankAndShearAssembly

variable {K : Type uK} {I : Type*} [Field K] [Fintype I]

/-- The linear family of external-row diagonal operators `y ↦ sevenPlaneDiagOp α y`. -/
def sevenPlaneDiagOpHom {J : Type*} (α : J → (Fin 3 → K)) :
    (Fin 3 → K) →ₗ[K] ((J → K) →ₗ[K] (J → K)) where
  toFun y := sevenPlaneDiagOp α y
  map_add' y₁ y₂ := by
    ext c j
    simp [sevenPlaneDiagOp, dotProduct_add, add_mul]
  map_smul' r y := by
    ext c j
    simp [sevenPlaneDiagOp, dotProduct_smul, mul_assoc]

/-- Commutation of all external-row diagonal operators `sevenPlaneDiagOpHom α y`. -/
theorem seven_plane_diagOpHom_comm {J : Type*} (α : J → (Fin 3 → K))
    (y z : Fin 3 → K) (x : J → K) :
    sevenPlaneDiagOpHom α y (sevenPlaneDiagOpHom α z x) =
      sevenPlaneDiagOpHom α z (sevenPlaneDiagOpHom α y x) := by
  ext j
  simp [sevenPlaneDiagOpHom, sevenPlaneDiagOp, mul_left_comm]

/-- Fundamental exact identity `E(c) y = B_J(D_y c)` directly on `MMRank.ExactAlgorithm`. -/
theorem seven_plane_ext_map_eq_mapB_diagOp
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I) (c : J → K) (y : Fin 3 → K) :
    sevenPlaneExtMapE alg α J c y =
      sevenPlaneMapB alg J (sevenPlaneDiagOp (fun j : J => α j.1) y c) := by
  simp only [sevenPlaneExtMapE, sevenPlaneMapB, sevenPlaneDiagOp,
    Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change c j • ((α j.1 ⬝ᵥ y) • alg.V j.1) = ((α j.1 ⬝ᵥ y) * c j) • alg.V j.1
  rw [smul_smul, mul_comm]

/-- Kernel characterization `c ∈ ker E ↔ ∀ y, D_y c ∈ ker B_J` directly on `MMRank.ExactAlgorithm`. -/
theorem seven_plane_mem_ext_ker_iff_diagOp_mem_B_ker
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (α : I → (Fin 3 → K)) (J : Set I) (c : J → K) :
    c ∈ (sevenPlaneExtMapE alg α J).ker ↔
      ∀ y : Fin 3 → K, sevenPlaneDiagOp (fun j : J => α j.1) y c ∈ (sevenPlaneMapB alg J).ker := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hc y
    rw [LinearMap.mem_ker, ← seven_plane_ext_map_eq_mapB_diagOp]
    simp [hc]
  · intro hB
    apply LinearMap.ext
    intro y
    rw [seven_plane_ext_map_eq_mapB_diagOp]
    exact LinearMap.mem_ker.mp (hB y)
end ExactAlgorithmRankAndShearAssembly
end MMRank.ExactAlgorithm
