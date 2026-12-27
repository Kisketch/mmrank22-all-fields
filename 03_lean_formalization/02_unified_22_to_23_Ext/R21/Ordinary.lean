import R21.Outside

set_option autoImplicit false

open Matrix Module
open scoped Classical
namespace R21.Outside

noncomputable def contract {K : Type*} [Field K] (r : Vec K →ₗ[K] K) :
    Mat K →ₗ[K] Vec K where
  toFun M j := r (fun i => M i j)
  map_add' A B := by
    ext j
    exact map_add r (fun i => A i j) (fun i => B i j)
  map_smul' c A := by
    ext j
    exact map_smul r c (fun i => A i j)

noncomputable def injectRow {K : Type*} [Field K] (y : Vec K) : Vec K →ₗ[K] Mat K where
  toFun f := vecMulVec y f
  map_add' _ _ := by ext; simp [vecMulVec, mul_add]
  map_smul' _ _ := by ext; simp [vecMulVec, mul_left_comm]

theorem contract_outer {K : Type*} [Field K] (r : Vec K →ₗ[K] K) (y f : Vec K) :
    contract r (vecMulVec y f) = r y • f := by
  funext j
  change r (fun i => y i * f j) = r y * f j
  rw [show (fun i => y i * f j) = f j • y by ext; simp [mul_comm], map_smul,
    smul_eq_mul, mul_comm]

theorem column_expansion {K : Type*} [Field K] (M : Mat K) :
    M = ∑ j : Fin 3, vecMulVec (fun i => M i j) (Pi.single j (1 : K)) := by
  ext r s
  simp [Matrix.sum_apply, vecMulVec, Pi.single_apply, mul_ite]

theorem factor_ordinary {K D : Type*} [Field K] [AddCommGroup D] [Module K D]
    {I : Type*} [Fintype I] (a : I → Vec K →ₗ[K] K) (B : (I → K) →ₗ[K] Mat K)
    (i : I) (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f)
    (T : (I → K) →ₗ[K] D) (hker : ∀ k, B k = 0 → T k = 0)
    (hgroup : ∀ k, T (Split.cut a ⊤ i k) = T k) :
    ∃ L : Vec K →ₗ[K] D, ∀ k, T k = L (contract (a i) (B k)) := by
  have hs : Function.Surjective B := by
    apply outer_synthesis
    intro y f
    obtain ⟨k,hk⟩ := hread f
    exact ⟨_, hk y⟩
  obtain ⟨s, hs'⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let P := T.comp s
  have hp (k : I → K) : P (B k) = T k := by
    have h : B (s (B k)) = B k := DFunLike.congr_fun hs' (B k)
    have h' := hker (s (B k) - k) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp ((map_sub T _ _).symm.trans h')
  let L := P.comp (injectRow y₀)
  have houter (y f : Vec K) : P (vecMulVec y f) = L (contract (a i) (vecMulVec y f)) := by
    obtain ⟨k, hk⟩ := hread f
    have hz : Split.diag a y₀ k = k := by ext; simp [Split.diag, hbase]
    have he : Split.cut a ⊤ i (Split.diag a y k) = a i y • Split.cut a ⊤ i k := by
      ext j
      simp only [Split.cut, Split.diag, Pi.smul_apply, smul_eq_mul]
      split
      · rename_i h; rw [h y trivial]
      · rw [mul_zero]
    rw [contract_outer, map_smul]
    change _ = a i y • P (vecMulVec y₀ f)
    rw [← hk, ← hk, hz, hp, hp, ← hgroup (Split.diag a y k), he, map_smul, hgroup]
  refine ⟨L, fun k => ?_⟩
  rw [← hp k, column_expansion (B k), map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => houter _ _

theorem scalar_ordinary {K : Type*} [Field K] {I : Type*} [Fintype I]
    (a : I → Vec K →ₗ[K] K) (B : (I → K) →ₗ[K] Mat K)
    (i : I) (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f)
    (T : (I → K) →ₗ[K] K) (hker : ∀ k, B k = 0 → T k = 0)
    (hgroup : ∀ k, T (Split.cut a ⊤ i k) = T k) :
    ∃ Z : Vec K, ∀ k, T k = a i ((B k) *ᵥ Z) := by
  obtain ⟨L,hL⟩ := factor_ordinary a B i y₀ hbase hread T hker hgroup
  let Z : Vec K := fun j => L (Pi.single j 1)
  refine ⟨Z, fun k => ?_⟩
  have he (M : Mat K) : M *ᵥ Z = ∑ j, Z j • (fun r => M r j) := by
    ext; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hvec (v : Vec K) : v = ∑ j, v j • Pi.single j (1 : K) := by
    ext; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [hL, he, hvec (contract (a i) (B k)), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

noncomputable def block {K : Type*} [Field K] {I : Type*}
    (a : I → Vec K →ₗ[K] K) (i : I) : (I → K) →ₗ[K] (I → K) where
  toFun := Split.cut a ⊤ i
  map_add' x y := by ext j; simp only [Split.cut, Pi.add_apply]; split <;> simp
  map_smul' c x := by ext j; simp only [Split.cut, Pi.smul_apply, RingHom.id_apply]; split <;> simp

theorem block_self {K : Type*} [Field K] {I : Type*}
    (a : I → Vec K →ₗ[K] K) (i : I) (k : I → K) :
    block a i (Split.cut a ⊤ i k) = block a i k := by
  change Split.cut a ⊤ i (Split.cut a ⊤ i k) = Split.cut a ⊤ i k
  ext j; simp only [Split.cut]; split <;> rfl

theorem ordinary_rank {K : Type*} [Field K] {I : Type*} [Fintype I]
    (a : I → Vec K →ₗ[K] K) (B : (I → K) →ₗ[K] Mat K)
    (i : I) (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f)
    (hproj : ∀ k, B k = 0 → B (Split.cut a ⊤ i k) = 0)
    (hout : ∃ k, Split.cut a ⊤ i k = 0 ∧ contract (a i) (B k) ≠ 0) :
    finrank K (B.comp (block a i)).range ≤ 2 := by
  let T := B.comp (block a i)
  obtain ⟨L,hl⟩ := factor_ordinary a B i y₀ hbase hread T hproj
    (fun k => congrArg B (block_self a i k))
  have hle : T.range ≤ L.range := by
    rintro _ ⟨k,rfl⟩
    exact ⟨_,(hl k).symm⟩
  obtain ⟨k,hk,hne⟩ := hout
  have hmem : contract (a i) (B k) ∈ L.ker := by
    rw [LinearMap.mem_ker, ← hl]
    change B (Split.cut a ⊤ i k) = 0
    rw [hk, map_zero]
  have hlt : (⊥ : Submodule K (Vec K)) < L.ker :=
    lt_of_le_not_ge bot_le (fun h => hne (h hmem))
  have hpos := Submodule.finrank_lt_finrank_of_lt hlt
  have hd := L.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  exact (Submodule.finrank_mono hle).trans (by omega)

theorem ordinary_coordinate {K : Type*} [Field K] {I : Type*} [Fintype I]
    (a : I → Vec K →ₗ[K] K) (B : (I → K) →ₗ[K] Mat K)
    (i : I) (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f)
    (hproj : ∀ k, B k = 0 → Split.cut a ⊤ i k ∈ Split.joint a B)
    (hout : ∃ k, Split.cut a ⊤ i k = 0 ∧ contract (a i) (B k) ≠ 0)
    (hr : ∀ v ∈ Split.joint a B, Split.cut a ⊤ i v ≠ 0 →
      3 ≤ finrank K (B.comp (block a i)).range) :
    finrank K (B.comp (block a i)).range ≤ 2 ∧
    (∀ k, B k = 0 → Split.cut a ⊤ i k = 0) ∧
    ∃ Z : Vec K, ∀ k, k i = a i ((B k) *ᵥ Z) := by
  have h2 := ordinary_rank a B i y₀ hbase hread (fun k hk => (hproj k hk).1) hout
  have hzero (k : I → K) (hk : B k = 0) : Split.cut a ⊤ i k = 0 := by
    by_contra he
    have hne : Split.cut a ⊤ i (Split.cut a ⊤ i k) ≠ 0 :=
      fun hz => he ((block_self a i k).symm.trans hz)
    exact (by omega : ¬ 3 ≤ finrank K (B.comp (block a i)).range) (hr _ (hproj k hk) hne)
  have hi (k : I → K) : Split.cut a ⊤ i k i = k i := by simp [Split.cut]
  refine ⟨h2, hzero, scalar_ordinary a B i y₀ hbase hread (LinearMap.proj i) ?_ hi⟩
  intro k hk
  exact (hi k).symm.trans (congrFun (hzero k hk) i)

theorem synth_single {K : Type*} [Field K] (J : Finset (Fin 21)) (V : Terms K) (j : J) :
    synth J V (Pi.single j 1) = V j := by
  change (∑ r : J, ((Pi.single j 1 : J → K) r) • V r) = V j
  simp [Pi.single_apply, ite_smul]

theorem outside_witness {K : Type*} [Field K] (J : Finset (Fin 21)) (V : Terms K)
    (a : J → Vec K →ₗ[K] K) (i : J) (hj : J.card = 14)
    (hsize : (Finset.univ.filter fun j => a j = a i).card ≤ 6)
    (hcap : (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7) :
    ∃ k, Split.cut a ⊤ i k = 0 ∧ contract (a i) (synth J V k) ≠ 0 := by
  have hex : ∃ j, a j ≠ a i ∧ contract (a i) (V j) ≠ 0 := by
    by_contra! h
    let s := Finset.univ.filter fun j => a j = a i
    let t := Finset.univ.filter fun j : J => contract (a i) (V j) = 0
    have hsub : Finset.univ ⊆ s ∪ t := by
      intro j _
      by_cases he : a j = a i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j he⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le s t)
    rw [Finset.card_univ, Fintype.card_coe, hj] at hle
    exact (by omega : ¬ 14 ≤ 6 + 7) (hle.trans (Nat.add_le_add hsize hcap))
  obtain ⟨j,hj',hne⟩ := hex
  refine ⟨Pi.single j 1, ?_, by rwa [synth_single]⟩
  ext t
  by_cases he : t = j
  · subst t
    have ht : ¬ ∀ y ∈ (⊤ : Submodule K (Vec K)), a j y = a i y :=
      fun h => hj' (LinearMap.ext fun y => h y trivial)
    simp only [Split.cut, ite_eq_right ht, Pi.zero_apply]
  · simp [Split.cut, he]

theorem physical_ordinary {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x z y₀ : Vec K) (hz : x ⬝ᵥ z = 1)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (hj : J.card = 14) (i : J) :
    let B := synth J V
    let a := alpha J U x y₀
    (∀ k, B k = 0 → Split.cut a ⊤ i k ∈ Split.joint a B) →
    (Finset.univ.filter fun j => a j = a i).card ≤ 6 →
    (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7 →
    (∀ v ∈ Split.joint a B, Split.cut a ⊤ i v ≠ 0 →
      3 ≤ finrank K (B.comp (block a i)).range) →
    finrank K (B.comp (block a i)).range ≤ 2 ∧
    (∀ C : Mat K, x ᵥ* C = 0 → Matrix.trace (W i * C) = 0) ∧
    ∃ Z : Vec K, (∀ k, k i = a i ((B k) *ᵥ Z)) ∧
      (∀ j : J, a i ((V j) *ᵥ Z) = if j = i then 1 else 0) := by
  intro B a hp hsize hcap hr
  have he := exterior_identity U V W h J x y₀ hoff hon
  have hbase : ∀ j, a j y₀ = 1 := fun j => inv_mul_cancel₀ (hon j)
  have hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f := by
    intro f
    obtain ⟨C,rfl⟩ := rows_surj x z hz f
    exact ⟨_, he C⟩
  obtain ⟨h2, _, Z, hZ⟩ := ordinary_coordinate a B i y₀ hbase hread hp
    (outside_witness J V a i hj hsize hcap) hr
  refine ⟨h2, ?_, Z, hZ, ?_⟩
  · intro C hC
    let k := readout J U W x y₀ C
    have hbk : B k = 0 := by
      have h0 := he C y₀
      change B (Split.diag a y₀ k) = _ at h0
      rw [show Split.diag a y₀ k = k by ext; simp [Split.diag, hbase], hC] at h0
      rw [h0]
      ext; simp [vecMulVec]
    have hk := hZ k
    rw [hbk, Matrix.zero_mulVec, map_zero] at hk
    exact (mul_eq_zero.mp (show form x (U i) y₀ * Matrix.trace (W i * C) = 0 from hk)).resolve_left (hon i)
  · intro j
    have ht := hZ (Pi.single j 1)
    change _ = a i ((synth J V _) *ᵥ Z) at ht
    rw [synth_single] at ht
    simpa [Pi.single_apply, eq_comm] using ht.symm

#print axioms factor_ordinary
#print axioms physical_ordinary
end R21.Outside
