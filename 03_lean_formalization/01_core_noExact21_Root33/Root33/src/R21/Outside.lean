import R21.BA
import R21.ExteriorSplit
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

open Matrix Module
open scoped Classical
namespace R21.Outside

abbrev Vec (K : Type*) := Fin 3 → K

noncomputable def rows {K : Type*} [Field K] (x : Vec K) :
    Mat K →ₗ[K] Vec K where
  toFun C := x ᵥ* C
  map_add' _ _ := Matrix.vecMul_add _ _ _
  map_smul' c C := by simp [Matrix.vecMul_smul]

noncomputable def form {K : Type*} [Field K] (x : Vec K) (M : Mat K) :
    Vec K →ₗ[K] K where
  toFun y := (x ᵥ* M) ⬝ᵥ y
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c y := by simp [dotProduct_smul]

noncomputable def alpha {K : Type*} [Field K] (J : Finset (Fin 21))
    (U : Terms K) (x y₀ : Vec K) (j : J) : Vec K →ₗ[K] K :=
  (form x (U j) y₀)⁻¹ • form x (U j)

noncomputable def synth {K : Type*} [Field K] (J : Finset (Fin 21)) (V : Terms K) :
    (J → K) →ₗ[K] Mat K where
  toFun k := ∑ j : J, k j • V j
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

noncomputable def readout {K : Type*} [Field K] (J : Finset (Fin 21))
    (U W : Terms K) (x y₀ : Vec K) : Mat K →ₗ[K] (J → K) where
  toFun C j := form x (U j) y₀ * Matrix.trace (W j * C)
  map_add' C D := by ext; simp [Matrix.mul_add, mul_add]
  map_smul' c C := by ext; simp [Matrix.mul_smul, mul_left_comm]

theorem trace_outer {K : Type*} [Field K] (x y : Vec K) (M : Mat K) :
    Matrix.trace (M * vecMulVec y x) = form x M y := by
  change _ = (x ᵥ* M) ⬝ᵥ y
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec, Matrix.of_apply,
    dotProduct, Matrix.vecMul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem exterior_identity {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x y₀ : Vec K)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (C : Mat K) (y : Vec K) :
    synth J V (Split.diag (alpha J U x y₀) y (readout J U W x y₀ C)) =
      vecMulVec y (x ᵥ* C) := by
  have hmul : vecMulVec y x * C = vecMulVec y (x ᵥ* C) := by
    ext; simp [Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  rw [← hmul, h.cyclic.cyclic C (vecMulVec y x)]
  let F (i : Fin 21) := (Matrix.trace (W i * C) * Matrix.trace (U i * vecMulVec y x)) • V i
  have he : ∑ i ∈ J, F i = ∑ i, F i := by
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i _ hi
    have hz : form x (U i) y = 0 := by
      change (x ᵥ* U i) ⬝ᵥ y = 0
      rw [hoff i hi, zero_dotProduct]
    simp only [F, trace_outer, hz, mul_zero, zero_smul]
  change _ = ∑ i, F i
  rw [← he, ← Finset.sum_attach]
  change (∑ j : J, (alpha J U x y₀ j y *
    (form x (U j) y₀ * Matrix.trace (W j * C))) • V j) = _
  apply Finset.sum_congr rfl
  intro j _
  simp only [F, trace_outer, alpha, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  rw [mul_assoc, mul_left_comm (form x (U j) y), inv_mul_cancel_left₀ (hon j), mul_comm]

theorem rows_surj {K : Type*} [Field K] (x z : Vec K) (hz : x ⬝ᵥ z = 1) :
    Function.Surjective (rows x) := by
  intro f
  refine ⟨vecMulVec z f, ?_⟩
  change x ᵥ* vecMulVec z f = f
  funext j
  change (∑ i, x i * (z i * f j)) = f j
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact (congrArg (· * f j) hz).trans (one_mul _)

theorem outer_synthesis {K : Type*} [Field K]
    {I : Type*} [Fintype I] (B : (I → K) →ₗ[K] Mat K)
    (h : ∀ y f : Vec K, vecMulVec y f ∈ B.range) : Function.Surjective B := by
  intro M
  change M ∈ B.range
  have he : M = ∑ i : Fin 3, vecMulVec (Pi.single i (1 : K)) (M i) := by
    ext r s
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply, ite_mul]
  rw [he]
  exact B.range.sum_mem fun _ _ => h _ _

theorem exterior_dimensions {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x z y₀ : Vec K) (hz : x ⬝ᵥ z = 1)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (hj : J.card = 14)
    (ht : finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2) :
    let B := synth J V
    let a := alpha J U x y₀
    let L := (readout J U W x y₀).comp (rows x).ker.subtype
    Function.Surjective B ∧ finrank K B.ker = 5 ∧ finrank K L.range = 4 ∧
    L.range ≤ Split.joint a B ∧
    (finrank K (Split.joint a B) = 4 ∨ finrank K (Split.joint a B) = 5) := by
  intro B a L
  have hid := exterior_identity U V W h J x y₀ hoff hon
  have hs := rows_surj x z hz
  have hb : Function.Surjective B := by
    apply outer_synthesis
    intro y f
    obtain ⟨C, rfl⟩ := hs f
    exact ⟨_, hid C y⟩
  have hm : finrank K (Mat K) = 9 := by simp [Mat, Module.finrank_matrix]
  have hb5 := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hb, finrank_top, hm, finrank_fintype_fun_eq_card,
    Fintype.card_coe, hj] at hb5
  have hx := (rows x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hm, finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hx
  have hr := L.finrank_range_add_finrank_ker
  change finrank K L.ker = 2 at ht
  have ha : ∀ j, a j y₀ = 1 := by
    intro j
    exact inv_mul_cancel₀ (hon j)
  have hle : L.range ≤ Split.joint a B := by
    rintro _ ⟨C, rfl⟩
    have hC : x ᵥ* C.val = 0 := C.property
    have hy (y : Vec K) : B (Split.diag a y (L C)) = 0 := by
      change synth J V (Split.diag (alpha J U x y₀) y (readout J U W x y₀ C.val)) = 0
      rw [hid, hC]
      ext; simp [vecMulVec]
    refine ⟨?_, hy⟩
    simpa only [show Split.diag a y₀ (L C) = L C by ext; simp [Split.diag, ha]] using hy y₀
  have hlo := Submodule.finrank_mono hle
  have hhi := Submodule.finrank_mono (show Split.joint a B ≤ B.ker from fun _ hk => hk.1)
  exact ⟨hb, by omega, by omega, hle, by omega⟩

theorem physical_split {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x z y₀ : Vec K) (hz : x ⬝ᵥ z = 1)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (hj : J.card = 14)
    (ht : finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2) :
    let B := synth J V
    let a := alpha J U x y₀
    let L := (readout J U W x y₀).comp (rows x).ker.subtype
    (∀ i k, k ∈ Split.joint a B → Split.cut a ⊤ i k ∈ Split.joint a B) ∨
    (L.range = Split.joint a B ∧
      ∃ (δ : Vec K →ₗ[K] K) (e : J), δ ≠ 0 ∧ δ y₀ = 0 ∧
        (∀ i k, B k = 0 → B (Split.cut a δ.ker i k) = 0) ∧
        (∀ i k, k ∈ L.range → Split.cut a δ.ker i k ∈ L.range) ∧
        (∃ k, B k = 0 ∧ Split.cut a δ.ker e k ∉ L.range) ∧
        (∀ i, (¬ ∀ y ∈ δ.ker, a i y = a e y) →
          ∀ k, B k = 0 → Split.cut a δ.ker i k ∈ L.range ∧ Split.cut a ⊤ i k ∈ L.range)) := by
  intro B a L
  obtain ⟨_, hb, hl, hle, hd⟩ := exterior_dimensions U V W h J x z y₀ hz hoff hon hj ht
  change finrank K B.ker = 5 at hb
  change finrank K L.range = 4 at hl
  change L.range ≤ Split.joint a B at hle
  change finrank K (Split.joint a B) = 4 ∨ finrank K (Split.joint a B) = 5 at hd
  rcases Split.exterior_split a B with hdim | hs | ⟨δ,e,hδ,hbase,hp,hn,⟨k,hk,he⟩,ho⟩
  · omega
  · exact Or.inl hs
  · have hlt : Split.joint a B < B.ker :=
      lt_of_le_not_ge (fun _ ht' => ht'.1) (fun h' => he (h' (hp e k hk)))
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
    right
    refine ⟨heq, ?_⟩
    rw [heq]
    exact ⟨δ,e,hδ,hbase y₀ (fun j => inv_mul_cancel₀ (hon j)),hp,hn,⟨k,hk,he⟩,ho⟩

#print axioms exterior_identity
#print axioms exterior_dimensions
#print axioms physical_split
end R21.Outside
