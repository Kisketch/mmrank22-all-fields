import MMRank.SupportedTestSpan
import MMRank.AlgorithmReflection
import MMRank.PhysicalContractions

set_option autoImplicit false

open Matrix Module MMRank
open scoped BigOperators

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

abbrev Vec (K : Type*) := Fin 3 → K
abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
abbrev Alg (K I : Type*) [Field K] [Fintype I] :=
  ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I

def supp (U : I → Mat K) (q a : Vec K) : Set I :=
  {i | trace (U i * vecMulVec q a) ≠ 0}

structure Pair (d : Alg K I) where
  q : Vec K
  a : Vec K
  z : Vec K
  r : Vec K
  hq : q ≠ 0
  ha : a ≠ 0
  hz : z ≠ 0
  hr : r ≠ 0
  left : (supp d.U q a).ncard = 3
  right : (supp d.V z r).ncard = 3
  sep : Disjoint (supp d.U q a) (supp d.V z r)

theorem outer_mul (v b c u : Vec K) :
    vecMulVec v b * vecMulVec c u = (b ⬝ᵥ c) • vecMulVec v u := by
  rw [vecMulVec_mul, vecMul_vecMulVec]
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

theorem outer_ne {v u : Vec K} (hv : v ≠ 0) (hu : u ≠ 0) : vecMulVec v u ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  exact fun h => mul_ne_zero hi hj (congrFun (congrFun h i) j)

namespace Pair

variable {d : Alg K I} (p : Pair d)

def F := supp d.U p.q p.a
def H := supp d.V p.z p.r
def J := (p.F ∪ p.H)ᶜ

theorem cardJ (len : Fintype.card I = 21) : p.J.ncard = 15 := by
  have h := (p.F ∪ p.H).ncard_add_ncard_compl
  rw [Set.ncard_union_eq (show Disjoint p.F p.H from p.sep) (Set.toFinite _) (Set.toFinite _),
    Nat.card_eq_fintype_card, len, show p.F.ncard = 3 from p.left,
    show p.H.ncard = 3 from p.right] at h
  unfold J
  omega

theorem orth : p.r ⬝ᵥ p.q = 0 := by
  have h := d.exact_formula (vecMulVec p.q p.a) (vecMulVec p.z p.r)
  rw [outer_mul, Coefficients.evaluate, Finset.sum_eq_zero] at h
  · exact (smul_eq_zero.mp h).resolve_right (outer_ne p.hz p.ha)
  · intro i _
    by_cases hi : trace (d.U i * vecMulVec p.q p.a) = 0
    · rw [hi, zero_mul, zero_smul]
    · have h' : trace (d.V i * vecMulVec p.z p.r) = 0 :=
        Classical.byContradiction fun hn => Set.disjoint_left.mp p.sep (show i ∈ supp d.U p.q p.a from hi) hn
      rw [h', mul_zero, zero_smul]

theorem pureF : Submodule.span K (d.V '' p.F) = fixedColumnSpace (Q := Fin 3) p.q := by
  refine d.rotate.span_eq_fixedColumnSpace_of_minimal_gamma_support
    p.F p.q p.hq p.a p.ha ?_ (by rw [F, p.left, Fintype.card_fin])
  intro i hi
  exact Classical.byContradiction hi

theorem pureH : Submodule.span K ((fun i => (d.U i)ᵀ) '' p.H) =
    fixedColumnSpace (Q := Fin 3) p.r := by
  refine d.reflect.span_eq_fixedColumnSpace_of_minimal_gamma_support
    p.H p.r p.hr p.z p.hz ?_ (by rw [H, p.right, Fintype.card_fin])
  intro i hi
  change trace ((d.V i)ᵀ * vecMulVec p.r p.z) = 0
  rw [show trace ((d.V i)ᵀ * vecMulVec p.r p.z) =
      trace (d.V i * (vecMulVec p.r p.z)ᵀ) from
      trace_transpose_mul (d.V i) (vecMulVec p.r p.z)ᵀ, transpose_vecMulVec]
  exact Classical.byContradiction hi

theorem vanishF {i : I} (hi : i ∈ p.F) (v b : Vec K) (hb : b ⬝ᵥ p.q = 0) :
    trace (d.V i * vecMulVec v b) = 0 := by
  have hm : d.V i ∈ fixedColumnSpace (Q := Fin 3) p.q := by
    rw [← p.pureF]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  obtain ⟨w, hw⟩ := hm
  change vecMulVec p.q w = d.V i at hw
  rw [← hw, trace_mul_comm, outer_mul, hb, zero_smul, trace_zero]

theorem vanishH {i : I} (hi : i ∈ p.H) (c u : Vec K) (hc : p.r ⬝ᵥ c = 0) :
    trace (d.U i * vecMulVec c u) = 0 := by
  have hm : (d.U i)ᵀ ∈ fixedColumnSpace (Q := Fin 3) p.r := by
    rw [← p.pureH]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  obtain ⟨w, hw⟩ := hm
  change vecMulVec p.r w = (d.U i)ᵀ at hw
  have he := congrArg Matrix.transpose hw
  rw [transpose_transpose, transpose_vecMulVec] at he
  rw [← he, outer_mul, hc, zero_smul, trace_zero]

theorem frame : ∃ t τ : Vec K, p.r ⬝ᵥ t = 0 ∧ τ ⬝ᵥ p.q = 0 ∧ τ ⬝ᵥ t = 1 := by
  let L : Vec K →ₗ[K] K := dotProductBilin K K p.r
  have hle : K ∙ p.q ≤ L.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (LinearMap.mem_ker.mpr p.orth)
  have hlt : K ∙ p.q < L.ker := by
    apply lt_of_le_of_ne hle
    intro he
    have hh := L.finrank_range_add_finrank_ker
    have hb := Submodule.finrank_le L.range
    rw [← he, finrank_span_singleton p.hq, Module.finrank_pi, Fintype.card_fin] at hh
    rw [Module.finrank_self] at hb
    omega
  obtain ⟨t, ht, hn⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨ρ, hρ⟩ := exists_dotProduct_eq_one p.q p.hq
  have hne : t ≠ (ρ ⬝ᵥ t) • p.q :=
    fun h => hn (Submodule.mem_span_singleton.mpr ⟨_, h.symm⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let b := Pi.single i (1 : K) - p.q i • ρ
  have hb : b ⬝ᵥ p.q = 0 := by simp [b, sub_dotProduct, smul_dotProduct, hρ]
  have hbt : b ⬝ᵥ t ≠ 0 := by
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    simpa [b, sub_dotProduct, smul_dotProduct, mul_comm] using (sub_ne_zero.mpr hi)
  refine ⟨t, (b ⬝ᵥ t)⁻¹ • b, LinearMap.mem_ker.mp ht, ?_, ?_⟩
  · rw [smul_dotProduct, hb, smul_zero]
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hbt]

end Pair
end Kernel21.D0