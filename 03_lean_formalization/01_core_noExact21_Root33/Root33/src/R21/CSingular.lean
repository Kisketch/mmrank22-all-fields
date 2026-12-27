import R21.CCut
import Mathlib.GroupTheory.CosetCover
import Mathlib.Algebra.Module.Submodule.Union

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def FullSides (D : Submodule K (Mat K)) : Prop :=
  (∀ B : Mat K, (∀ X ∈ D, B * X = 0) → B = 0) ∧
  (∀ C : Mat K, (∀ X ∈ D, X * C = 0) → C = 0)

def synthesis (W : Terms K) (J : Finset (Fin 21)) : (J → K) →ₗ[K] Mat K where
  toFun f := ∑ j : J, f j • W j
  map_add' := by intro f g; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c f; simp [smul_smul,Finset.smul_sum]

theorem SliceCover.synthesis_top (h : SliceCover U V W D J) (hs : FullSides D) :
    (synthesis W J).range = ⊤ := by
  classical
  by_contra hn
  obtain ⟨C,hC,hz⟩ := exists_nonzero_trace_annihilator _ hn
  apply hC
  apply hs.2
  intro X hX
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro B
  rw [← Matrix.mul_assoc,Matrix.mul_zero,trace_zero]
  apply hz
  refine ⟨fun j => trace (U j * X) * trace (V j * B),?_⟩
  rw [h X hX B,← Finset.sum_attach]
  rfl

theorem SliceCover.rank_product (h : SliceCover U V W D J) (hs : FullSides D)
    (X : Mat K) (hx : X ∈ D)
    (hactive : ∀ i ∈ J, trace (U i * X) = 0 → ∀ A ∈ D, trace (U i * A) = 0) :
    18 ≤ 3 * X.rank + J.card := by
  classical
  let a : Mat K →ₗ[K] (J → K) :=
    LinearMap.pi fun i => trace (U i * X) • slicePair (V i)
  have ha : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro B hb
    apply hs.1
    intro Y hy
    rw [h Y hy B]
    apply Finset.sum_eq_zero
    intro i hi
    have he := congrFun hb (⟨i,hi⟩ : J)
    change trace (U i * X) * trace (B * V i) = 0 at he
    rcases mul_eq_zero.mp he with hu|hv
    · rw [hactive i hi hu Y hy,zero_mul,zero_smul]
    · rw [trace_mul_comm (V i),hv,mul_zero,zero_smul]
  have hf : (synthesis W J).comp a = rightSlice X := by
    apply LinearMap.ext
    intro B
    change (∑ i : J, (trace (U i * X) * trace (B * V i)) • W i) = B * X
    rw [h X hx B,← Finset.sum_attach J]
    apply Finset.sum_congr rfl
    intro i _
    rw [trace_mul_comm B]
  have hk : (rightSlice X).ker.map a ≤ (synthesis W J).ker := by
    rintro _ ⟨x,he,rfl⟩
    change ((synthesis W J).comp a) x = 0
    rw [hf]
    exact he
  have hd := Submodule.finrank_mono hk
  rw [← (Submodule.equivMapOfInjective a ha _).finrank_eq] at hd
  have hr : (rightSlice X).range ≤ matricesInto (S := Fin 3) X.vecMulLinear.range := by
    rintro _ ⟨B,rfl⟩
    rw [mem_matricesInto]
    change (B * X).vecMulLinear.range ≤ _
    rw [rowLinear_mul]
    exact LinearMap.range_comp_le_range _ _
  have hu := Submodule.finrank_mono hr
  rw [finrank_matricesInto,← matrix_rank_eq_finrank_rowRange, Fintype.card_fin] at hu
  have h1 := (synthesis W J).finrank_range_add_finrank_ker
  have h2 := (rightSlice X).finrank_range_add_finrank_ker
  have hm : finrank K (Mat K) = 9 := by simp [Mat,Module.finrank_matrix]
  rw [h.synthesis_top hs,finrank_top,hm,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h1
  rw [hm] at h2
  omega

theorem SliceCover.singular_lower [Infinite K] (h : SliceCover U V W D J) (hs : FullSides D)
    (hr : ∀ X ∈ D, X.rank ≤ 2) : 12 ≤ J.card := by
  classical
  let I := { i : Fin 21 // i ∈ J ∧ ∃ X ∈ D, trace (U i * X) ≠ 0 }
  let L : I → Submodule K D := fun i => ((slicePair (U i)).domRestrict D).ker
  have hp : ∀ i, L i ≠ ⊤ := by
    intro i he
    obtain ⟨A,hA,hn⟩ := i.property.2
    have hm : (⟨A,hA⟩ : D) ∈ L i := by rw [he]; trivial
    apply hn
    rw [trace_mul_comm]
    exact hm
  obtain ⟨X,hX⟩ := Submodule.exists_forall_notMem_of_forall_ne_top L hp
  have ha : ∀ i ∈ J, trace (U i * X.val) = 0 → ∀ A ∈ D, trace (U i * A) = 0 := by
    intro i hi hz A hA
    by_contra hn
    apply hX ⟨i,hi,A,hA,hn⟩
    change trace (X.val * U i) = 0
    rwa [trace_mul_comm]
  have hb := h.rank_product hs _ X.property ha
  have := hr X.val X.property
  omega

end R21
