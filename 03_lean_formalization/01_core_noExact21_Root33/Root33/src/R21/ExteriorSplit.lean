import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

open Module
open scoped Classical
namespace R21.Split

noncomputable def diag {K I Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
    (a : I → Y →ₗ[K] K) (y : Y) (k : I → K) : I → K :=
  fun i => a i y * k i

noncomputable def joint {K I Y V : Type*} [Field K] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V) :
    Submodule K (I → K) where
  carrier := {k | B k = 0 ∧ ∀ y, B (diag a y k) = 0}
  zero_mem' := by exact ⟨map_zero B, fun y => by rw [show diag a y 0 = 0 by ext; simp [diag], map_zero]⟩
  add_mem' := by
    rintro k l ⟨hk, hk'⟩ ⟨hl, hl'⟩
    refine ⟨by rw [map_add, hk, hl, add_zero], fun y => ?_⟩
    rw [show diag a y (k + l) = diag a y k + diag a y l by ext; simp [diag, mul_add],
      map_add, hk', hl', add_zero]
  smul_mem' := by
    rintro c k ⟨hk, hk'⟩
    refine ⟨by rw [map_smul, hk, smul_zero], fun y => ?_⟩
    rw [show diag a y (c • k) = c • diag a y k by ext; simp [diag, mul_left_comm],
      map_smul, hk', smul_zero]

noncomputable def cut {K I Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]
    (a : I → Y →ₗ[K] K) (H : Submodule K Y) (i : I) (k : I → K) : I → K :=
  fun j => if ∀ y ∈ H, a j y = a i y then k j else 0

theorem project {K I Y : Type*} [Field K] [Fintype I] [AddCommGroup Y] [Module K Y]
    (a : I → Y →ₗ[K] K) (H : Submodule K Y) (P : Submodule K (I → K))
    (stable : ∀ y ∈ H, ∀ k ∈ P, diag a y k ∈ P) (i : I) (k : I → K) (hk : k ∈ P) :
    cut a H i k ∈ P := by
  let same (j : I) := ∀ y ∈ H, a j y = a i y
  have aux (s : Finset I) : ∃ v ∈ P, (∀ j, same j → v j = k j) ∧
      ∀ j ∈ s, ¬ same j → v j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨k, hk, fun _ _ => rfl, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨v, hv, he, hz⟩ := ih
      by_cases h : same j
      · refine ⟨v, hv, he, ?_⟩
        intro t ht hn
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (hn h).elim
        · exact hz t ht hn
      unfold same at h
      push Not at h
      obtain ⟨y, hy, hn⟩ := h
      let c := a i y - a j y
      have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
      refine ⟨c⁻¹ • (diag a y v - a j y • v),
        P.smul_mem _ (P.sub_mem (stable y hy v hv) (P.smul_mem _ hv)), ?_, ?_⟩
      · intro t ht
        simp only [Pi.smul_apply, Pi.sub_apply, diag, smul_eq_mul, ht y hy, ← sub_mul]
        change c⁻¹ * (c * v t) = k t
        rw [inv_mul_cancel_left₀ hc, he t ht]
      · intro t ht hn'
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp [diag]
        · simp [diag, hz t ht hn']
  obtain ⟨v, hv, he, hz⟩ := aux Finset.univ
  suffices cut a H i k = v by rwa [this]
  funext j
  by_cases hj : same j
  · exact (ite_eq_left hj).trans (he j hj).symm
  · exact (ite_eq_right hj).trans (hz j (Finset.mem_univ _) hj).symm

theorem assemble {K I Y : Type*} [Field K] [Fintype I] [AddCommGroup Y] [Module K Y]
    (a : I → Y →ₗ[K] K) (H : Submodule K Y) (P : Submodule K (I → K))
    (k : I → K) (h : ∀ i, cut a H i k ∈ P) : k ∈ P := by
  suffices ∀ s : Finset I, ∀ v : I → K, (∀ j ∉ s, v j = 0) →
      (∀ i, cut a H i v ∈ P) → v ∈ P from this Finset.univ k (by simp) h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v hv _
    rw [show v = 0 by funext j; exact hv j (by simp)]
    exact P.zero_mem
  | @insert i s _ ih =>
    intro v hz hp
    have hr : v - cut a H i v ∈ P := by
      apply ih
      · intro j hj
        by_cases hji : j = i
        · subst j; simp [cut]
        · simp [cut, hz j (by simp [hji, hj])]
      · intro j
        by_cases hji : ∀ y ∈ H, a j y = a i y
        · have he : cut a H j (v - cut a H i v) = 0 := by
            funext t
            by_cases ht : ∀ y ∈ H, a t y = a j y
            · have hi : ∀ y ∈ H, a t y = a i y :=
                fun y hy => (ht y hy).trans (hji y hy)
              simp only [cut, Pi.sub_apply, ite_eq_left ht, ite_eq_left hi, sub_self, Pi.zero_apply]
            · simp [cut, ht]
          rw [he]; exact P.zero_mem
        · have he : cut a H j (v - cut a H i v) = cut a H j v := by
            funext t
            by_cases ht : ∀ y ∈ H, a t y = a j y
            · have hi : ¬ ∀ y ∈ H, a t y = a i y :=
                fun he => hji fun y hy => (ht y hy).symm.trans (he y hy)
              simp only [cut, Pi.sub_apply, ite_eq_left ht, ite_eq_right hi, sub_zero]
            · simp [cut, ht]
          rw [he]; exact hp j
    simpa only [sub_add_cancel] using P.add_mem hr (hp i)

theorem one_more {K I : Type*} [Field K] [Fintype I]
    (N P : Submodule K (I → K)) (hle : N ≤ P)
    (hd : ¬ finrank K N + 2 ≤ finrank K P)
    (w : I → K) (hw : w ∈ P) (hn : w ∉ N) (k : I → K) (hk : k ∈ P) :
    ∃ (n : I → K) (c : K), n ∈ N ∧ k = n + c • w := by
  let S := N ⊔ Submodule.span K {w}
  have hws : w ∈ S := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hlt : N < S := lt_of_le_not_ge le_sup_left fun h => hn (h hws)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hs : S = P := Submodule.eq_of_le_of_finrank_le
    (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)) (by omega)
  have hm : k ∈ S := hs.symm ▸ hk
  obtain ⟨n, hn', z, hz, he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨n, c, hn', he.symm⟩

theorem ordinary_project {K I Y V : Type*} [Field K] [Fintype I] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V)
    (H : Submodule K Y) (i : I)
    (hn : ∀ k, B k = 0 → cut a H i k ∈ joint a B) (k : I → K) (hk : B k = 0) :
    cut a ⊤ i k ∈ joint a B := by
  let p : (I → K) →ₗ[K] (I → K) :=
    { toFun := cut a H i
      map_add' := by intro x y; ext j; simp only [cut, Pi.add_apply]; split <;> simp
      map_smul' := by intro c x; ext j; simp only [cut, Pi.smul_apply, RingHom.id_apply]; split <;> simp }
  have stable : ∀ y ∈ (⊤ : Submodule K Y), ∀ v ∈ (joint a B).comap p,
      diag a y v ∈ (joint a B).comap p := by
    intro y _ v hv
    change cut a H i v ∈ joint a B at hv
    change cut a H i (diag a y v) ∈ joint a B
    have he : cut a H i (diag a y v) = cut a H i (diag a y (cut a H i v)) := by
      ext j; simp only [cut, diag]; split <;> rfl
    rw [he]
    exact hn _ (hv.2 y)
  have h := project a ⊤ ((joint a B).comap p) stable i k (hn k hk)
  change cut a H i (cut a ⊤ i k) ∈ joint a B at h
  have he : cut a H i (cut a ⊤ i k) = cut a ⊤ i k := by
    ext j
    by_cases ht : ∀ y ∈ (⊤ : Submodule K Y), a j y = a i y
    · have hs : ∀ y ∈ H, a j y = a i y := fun y _ => ht y trivial
      simp only [cut, ite_eq_left hs]
    · simp only [cut, ite_eq_right ht, ite_self]
  rwa [he] at h

theorem exceptional {K I Y V : Type*} [Field K] [Fintype I] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V)
    (H : Submodule K Y) (hd : ¬ finrank K (joint a B) + 2 ≤ finrank K B.ker)
    (hp : ∀ i k, B k = 0 → B (cut a H i k) = 0)
    (hn : ∀ i k, k ∈ joint a B → cut a H i k ∈ joint a B)
    (e : I) (w : I → K) (hw : B w = 0) (he : cut a H e w ∉ joint a B)
    (i : I) (hi : ¬ ∀ y ∈ H, a i y = a e y) (k : I → K) (hk : B k = 0) :
    cut a H i k ∈ joint a B := by
  have hle : joint a B ≤ B.ker := fun _ h => h.1
  obtain ⟨n, c, hmem, h⟩ := one_more _ _ hle hd _ (hp e w hw) he _ hk
  rw [h]
  have hzero : cut a H i (n + c • cut a H e w) = cut a H i n := by
    ext j
    by_cases ht : ∀ y ∈ H, a j y = a i y
    · have hh : ¬ ∀ y ∈ H, a j y = a e y :=
        fun he' => hi fun y hy => (ht y hy).symm.trans (he' y hy)
      simp only [cut, Pi.add_apply, Pi.smul_apply, ite_eq_right hh, smul_zero, add_zero]
    · simp only [cut, ite_eq_right ht]
  rw [hzero]
  exact hn i n hmem

theorem exterior_split {K I Y V : Type*} [Field K] [Fintype I]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
    (a : I → Y →ₗ[K] K) (B : (I → K) →ₗ[K] V) :
    finrank K (joint a B) + 2 ≤ finrank K B.ker ∨
    (∀ i k, k ∈ joint a B → cut a ⊤ i k ∈ joint a B) ∨
    ∃ (δ : Y →ₗ[K] K) (e : I), δ ≠ 0 ∧
      (∀ y, (∀ i, a i y = 1) → δ y = 0) ∧
      (∀ i k, B k = 0 → B (cut a δ.ker i k) = 0) ∧
      (∀ i k, k ∈ joint a B → cut a δ.ker i k ∈ joint a B) ∧
      (∃ k, B k = 0 ∧ cut a δ.ker e k ∉ joint a B) ∧
      (∀ i, (¬ ∀ y ∈ δ.ker, a i y = a e y) →
        ∀ k, B k = 0 → cut a δ.ker i k ∈ joint a B ∧ cut a ⊤ i k ∈ joint a B) := by
  refine or_iff_not_imp_left.mpr fun hd => ?_
  by_cases hs : ∀ y, ∀ k ∈ joint a B, diag a y k ∈ joint a B
  · exact Or.inl (project a ⊤ _ (fun y _ => hs y))
  push Not at hs
  obtain ⟨v, q, hq, hv⟩ := hs
  let w := diag a v q
  have hw : B w = 0 := hq.2 v
  have hne : ∃ t, B (diag a t w) ≠ 0 := by
    by_contra! h
    exact hv ⟨hw, h⟩
  obtain ⟨t, ht⟩ := hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K ht
  let δ : Y →ₗ[K] K :=
    { toFun := fun y => f (B (diag a y w))
      map_add' := by
        intro y z
        rw [show diag a (y + z) w = diag a y w + diag a z w by ext; simp [diag, add_mul],
          map_add, map_add]
      map_smul' := by
        intro c y
        rw [show diag a (c • y) w = c • diag a y w by ext; simp [diag, mul_assoc],
          map_smul, map_smul, RingHom.id_apply] }
  have hδ : δ ≠ 0 := fun h => hf (show δ t = 0 by rw [h]; rfl)
  have hbase : ∀ y, (∀ i, a i y = 1) → δ y = 0 := by
    intro y hy
    change f (B (diag a y w)) = 0
    rw [show diag a y w = w by ext; simp [diag, hy], hw, map_zero]
  have hle : joint a B ≤ B.ker := fun _ h => h.1
  have reduce (k : I → K) (hk : B k = 0) :
      ∃ c : K, ∀ y, B (diag a y k) = c • B (diag a y w) := by
    obtain ⟨n, c, hn, rfl⟩ := one_more _ _ hle hd w hw hv k hk
    refine ⟨c, fun y => ?_⟩
    rw [show diag a y (n + c • w) = diag a y n + c • diag a y w by
      ext; simp [diag, mul_add, mul_left_comm], map_add, map_smul, hn.2 y, zero_add]
  have comm (y z : Y) (k : I → K) : diag a y (diag a z k) = diag a z (diag a y k) := by
    ext; simp [diag, mul_left_comm]
  have hkill (y : Y) (hy : y ∈ δ.ker) : B (diag a y w) = 0 := by
    obtain ⟨c, hc⟩ := reduce (diag a y q) (hq.2 y)
    have he : B (diag a y w) = c • B (diag a v w) := by
      unfold w; rw [comm y v q]; exact hc v
    have hnv : f (B (diag a v w)) ≠ 0 := by
      obtain ⟨b, hb⟩ := reduce (diag a t q) (hq.2 t)
      intro h
      apply hf
      have he' : B (diag a t w) = b • B (diag a v w) := by
        unfold w; rw [comm t v q]; exact hb v
      rw [he', map_smul, h, smul_zero]
    change f (B (diag a y w)) = 0 at hy
    rw [he, map_smul, smul_eq_mul] at hy
    rw [he, (mul_eq_zero.mp hy).resolve_right hnv, zero_smul]
  have hsB : ∀ y ∈ δ.ker, ∀ k ∈ B.ker, diag a y k ∈ B.ker := by
    intro y hy k hk
    obtain ⟨c, hc⟩ := reduce k hk
    exact LinearMap.mem_ker.mpr (by rw [hc, hkill y hy, smul_zero])
  have hsN : ∀ y ∈ δ.ker, ∀ k ∈ joint a B, diag a y k ∈ joint a B := by
    intro y hy k hk
    refine ⟨hk.2 y, fun z => ?_⟩
    rw [comm]
    exact hsB y hy _ (hk.2 z)
  have hp : ∀ i k, B k = 0 → B (cut a δ.ker i k) = 0 :=
    fun i k hk => project a δ.ker B.ker hsB i k hk
  have hn := project a δ.ker (joint a B) hsN
  have hex : ∃ e, cut a δ.ker e w ∉ joint a B := by
    by_contra! h
    exact hv (assemble a δ.ker _ w h)
  obtain ⟨e, he⟩ := hex
  refine Or.inr ⟨δ, e, hδ, hbase, hp, hn, ⟨w, hw, he⟩, ?_⟩
  intro i hi k hk
  have ho := exceptional a B δ.ker hd hp hn e w hw he i hi
  exact ⟨ho k hk, ordinary_project a B δ.ker i ho k hk⟩

#print axioms exterior_split
end R21.Split
