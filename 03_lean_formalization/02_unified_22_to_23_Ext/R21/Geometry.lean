import Mathlib.Algebra.Module.Submodule.Union
import R21.Group
import R21.StableBridge

set_option autoImplicit false

open Module Matrix
open scoped Classical
namespace R21.Outside

noncomputable def evalD {K I : Type*} [Field K] (a : I → Vec K →ₗ[K] K) (y : Vec K) :
    (I → K) →ₗ[K] (I → K) where
  toFun := Split.diag a y
  map_add' _ _ := by ext; simp [Split.diag, mul_add]
  map_smul' _ _ := by ext; simp [Split.diag, mul_left_comm]

theorem rank_filter {K I : Type*} [Field K] [Fintype I]
    (B : (I → K) →ₗ[K] Mat K) (a : I → Vec K →ₗ[K] K)
    (i : I) (y : Vec K) (hy : a i y = 0) :
    finrank K (B.comp (block a i)).range + finrank K (B.comp (evalD a y)).range +
      finrank K (Split.joint a B) ≤ Fintype.card I := by
  let D := B.comp (evalD a y)
  let T := B.domRestrict D.ker
  have hle : (B.comp (block a i)).range ≤ T.range := by
    rintro _ ⟨k,rfl⟩
    have hz : evalD a y (block a i k) = 0 := by
      ext j
      change a j y * Split.cut a ⊤ i k j = 0
      rw [Split.stable_cut_apply]
      split
      · rename_i h
        rw [(Split.mem_stableGroup a i j).mp h, hy, zero_mul]
      · exact mul_zero _
    exact ⟨⟨block a i k, LinearMap.mem_ker.mpr (by change B _ = 0; rw [hz, map_zero])⟩,rfl⟩
  have hN : Split.joint a B ≤ T.ker.map D.ker.subtype := by
    intro k hk
    exact ⟨⟨k,hk.2 y⟩, hk.1, rfl⟩
  have h1 := Submodule.finrank_mono hN
  rw [Submodule.finrank_map_subtype_eq] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := T.finrank_range_add_finrank_ker
  have h4 := D.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h4
  change _ + finrank K D.range + _ ≤ _
  omega

theorem contract_kernel {K : Type*} [Field K] (r : Vec K →ₗ[K] K)
    (y₀ : Vec K) (hy : r y₀ = 1) : finrank K (contract r).ker = 6 := by
  have hs : Function.Surjective (contract r) := by
    intro f
    exact ⟨vecMulVec y₀ f, by rw [contract_outer,hy,one_smul]⟩
  have hd := (contract r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_fintype_fun_eq_card,
    Fintype.card_fin,show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at hd
  omega

theorem outside_six {K : Type*} [Field K] (J : Finset (Fin 21)) (V : Terms K)
    (a : J → Vec K →ₗ[K] K) (i : J)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f) :
    (contract (a i)).ker ≤
    Submodule.span K ((fun j : J => V j) '' (↑(Finset.univ \ Split.stableGroup a i) : Set J)) := by
  intro M hM
  rw [column_expansion M]
  apply Submodule.sum_mem
  intro t _
  let y : Vec K := fun j => M j t
  have hy : a i y = 0 := congrFun (LinearMap.mem_ker.mp hM) t
  obtain ⟨k, hk⟩ := hread (Pi.single t 1)
  rw [← hk]
  change (∑ j : J, (a j y * k j) • V j) ∈ _
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j ∈ Split.stableGroup a i
  · rw [(Split.mem_stableGroup a i j).mp hj, hy, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩, rfl⟩

theorem away_span {K : Type*} [Field K] (J : Finset (Fin 21)) (V : Terms K)
    (a : J → Vec K →ₗ[K] K) (i : J)
    (y : Vec K) (hy : ∀ j, a j y = 0 ↔ a j = a i) :
    Submodule.span K ((fun j : J => V j) '' (↑(Finset.univ \ Split.stableGroup a i) : Set J)) ≤
      ((synth J V).comp (evalD a y)).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  have hne : a j y ≠ 0 := fun h =>
    (Finset.mem_sdiff.mp hj).2 ((Split.mem_stableGroup a i j).mpr ((hy j).mp h))
  refine ⟨Pi.single j (a j y)⁻¹, ?_⟩
  have he : evalD a y (Pi.single j (a j y)⁻¹) = Pi.single j 1 := by
    funext t
    change a t y * (Pi.single j (a j y)⁻¹ : J → K) t = _
    by_cases h : t = j
    · subst t; simp [hne]
    · simp [h]
  rw [LinearMap.comp_apply, he, synth_single]

theorem separator {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (a : I → Vec K →ₗ[K] K) (i : I) (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1) :
    ∃ y, ∀ j, a j y = 0 ↔ a j = a i := by
  let T := {j : I // a j ≠ a i}
  let d : T → Module.Dual K (Vec K) := fun j => a j.val - a i
  have he (j : T) : ∃ z ∈ (⊤ : Submodule K (Vec K)), d j z ≠ 0 := by
    by_contra! h
    exact j.property (sub_eq_zero.mp (show d j = 0 from LinearMap.ext fun z => h z trivial))
  obtain ⟨z,_,hn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (⊤ : Submodule K (Vec K)) d he
  refine ⟨z - a i z • y₀, fun j => ?_⟩
  rw [map_sub,map_smul, hbase, smul_eq_mul, mul_one]
  constructor
  · intro h
    by_contra hh
    exact hn ⟨j,hh⟩ h
  · intro h; rw [h, sub_self]

theorem strict_group_rank {K : Type*} [Field K] [Infinite K]
    (J : Finset (Fin 21)) (V : Terms K) (a : J → Vec K →ₗ[K] K) (i : J)
    (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f)
    (hj : J.card = 14)
    (hsize : (Split.stableGroup a i).card ≤ 6)
    (hcap : (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7) :
    finrank K ((synth J V).comp (block a i)).range + 7 +
      finrank K (Split.joint a (synth J V)) ≤ 14 := by
  obtain ⟨y,hy⟩ := separator a i y₀ hbase
  have hr := rank_filter (synth J V) a i y ((hy i).mpr rfl)
  rw [Fintype.card_coe,hj] at hr
  have hle := (outside_six J V a i hread).trans (away_span J V a i y hy)
  have hn : ¬ ((synth J V).comp (evalD a y)).range ≤ (contract (a i)).ker := by
    intro h
    have hsub : Finset.univ \ Split.stableGroup a i ⊆
        Finset.univ.filter (fun j : J => contract (a i) (V j) = 0) := by
      intro j hj'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact h (away_span J V a i y hy (Submodule.subset_span ⟨j,hj',rfl⟩))
    have hcard := (Finset.card_le_card hsub).trans hcap
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,Fintype.card_coe,hj] at hcard
    omega
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hn)
  rw [contract_kernel (a i) y₀ (hbase i)] at hlt
  omega

#print axioms strict_group_rank
end R21.Outside
