import R21.MixedProjection
set_option autoImplicit false
open Module Matrix
open scoped Classical
namespace R21.Outside

theorem different_support {K I : Type*} [Field K]
    (Z : I → Vec K) (hdir : ∀ ⦃i j⦄, i ≠ j → ∀ c : K, evalZ (Z i) ≠ c • evalZ (Z j))
    (i j : I) (hi : evalZ (Z i) ≠ 0) (hj : evalZ (Z j) ≠ 0)
    (w : Vec K →ₗ[K] K) (s t : K)
    (hsi : evalZ (Z i) = s • w) (htj : evalZ (Z j) = t • w) : i = j := by
  by_contra h
  have ht : t ≠ 0 := by intro ht; apply hj; rw [htj, ht, zero_smul]
  apply hdir h (s * t⁻¹)
  rw [hsi,htj,smul_smul,mul_assoc,inv_mul_cancel₀ ht,mul_one]

theorem mixed_two_hits {K I : Type*} [Field K] [Fintype I]
    (e s : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Basis (Fin 3) K (Vec K))
    (f : Fin 2 → Vec K →ₗ[K] K) (g : I → K)
    (a : I → Vec K →ₗ[K] K) (Z : I → Vec K)
    (hdual : ∀ j k t, u j k (v j t) = if k = t then 1 else 0)
    (hr : ∀ i j l y t, (if l = j then (t ⬝ᵥ Z i) * a i y else 0) =
      (s j ⬝ᵥ Z i) * (∑ k, u j k y * a i (v j k) * GSix.test (R j k) (e l) t) +
        f j y * (g i * GSix.test T (e l) t))
    (hn : 3 ≤ Fintype.card I) (ha : ∀ i, a i ≠ 0)
    (hz : ∀ i, evalZ (Z i) ≠ 0)
    (hdir : ∀ ⦃i j⦄, i ≠ j → ∀ c : K, evalZ (Z i) ≠ c • evalZ (Z j))
    (hf : ∀ j, f j ≠ 0) :
    2 ≤ (Finset.univ.filter fun k =>
      GSix.test (R 0 k) (e 0) (s 1) ≠ 0 ∧ GSix.test (R 0 k) (e 1) (s 0) = 0).card := by
  obtain ⟨j,w,hp⟩ := project_mixed e s R T u v f g a Z hdual hr
  have hk : ∃ k, f j (v j k) ≠ 0 := by
    by_contra! h
    exact hf j ((v j).ext fun k => h k)
  obtain ⟨k,hk⟩ := hk
  let bad := Finset.univ.filter fun i => a i (v j k) ≠ 0
  have he (i : I) (hi : i ∈ bad) : evalZ (Z i) = (s j ⬝ᵥ Z i) • w k := by
    have hne := (Finset.mem_filter.mp hi).2
    have eq := hp i k
    rw [← smul_smul] at eq
    exact (smul_right_injective _ hne) eq
  have hbad : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi i' hi'
    exact different_support Z hdir i i' (hz i) (hz i') _ _ _ (he i hi) (he i' hi')
  let good := Finset.univ \ bad
  have hgood : 2 ≤ good.card := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    rw [Finset.card_univ] at hh
    change 2 ≤ (Finset.univ \ bad).card
    omega
  have evaluate (i : I) (b l : Fin 2) (r : Fin 3) (t : Vec K) :
      (if l = b then (t ⬝ᵥ Z i) * a i (v b r) else 0) =
      (s b ⬝ᵥ Z i) * (a i (v b r) * GSix.test (R b r) (e l) t) +
        f b (v b r) * (g i * GSix.test T (e l) t) := by
    simpa [hdual,ite_mul] using hr i b l (v b r) t
  have clean (i : I) (hi : i ∈ good) (l : Fin 2) (t : Vec K) :
      g i * GSix.test T (e l) t = 0 := by
    have hzero : a i (v j k) = 0 := by
      by_contra h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have h := evaluate i j l k t
    simp only [hzero,mul_zero,zero_mul,ite_self,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hk
  have active (i : I) (b : Fin 2) : ∃ r, a i (v b r) ≠ 0 := by
    by_contra! h
    exact ha i ((v b).ext fun r => h r)
  choose p hact using active
  have hrow (i : I) (hi : i ∈ good) (b : Fin 2) :
      evalZ (Z i) = (s b ⬝ᵥ Z i) • colRead (R b (p i b)) (e b) := by
    apply LinearMap.ext
    intro t
    have hh := evaluate i b b (p i b) t
    rw [ite_eq_left rfl, clean i hi, mul_zero, add_zero] at hh
    change t ⬝ᵥ Z i = (s b ⬝ᵥ Z i) * GSix.test (R b (p i b)) (e b) t
    exact mul_right_cancel₀ (hact i b) (hh.trans (by ring))
  have hs (i : I) (hi : i ∈ good) (b : Fin 2) : s b ⬝ᵥ Z i ≠ 0 := by
    intro hzero
    apply hz i
    rw [hrow i hi b, hzero, zero_smul]
  let pick := fun i => p i 0
  have hinj : Set.InjOn pick ↑good := by
    intro i hi i' hi' heq
    change p i 0 = p i' 0 at heq
    have hh := hrow i hi 0
    rw [heq] at hh
    exact different_support Z hdir i i' (hz i) (hz i') _ _ _ hh (hrow i' hi' 0)
  have hle : 2 ≤ (good.image pick).card := by
    rw [Finset.card_image_of_injOn hinj]
    exact hgood
  refine hle.trans (Finset.card_le_card ?_)
  intro r hr'
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr'
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro heq
    have hh := evaluate i 0 0 (pick i) (s 1)
    rw [ite_eq_left rfl,clean i hi,heq,mul_zero,mul_zero,mul_zero,add_zero] at hh
    exact mul_ne_zero (hs i hi 1) (hact i 0) hh
  · have hh := evaluate i 0 1 (pick i) (s 0)
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0),clean i hi,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (hs i hi 0))).resolve_left
      (hact i 0)

theorem intersect_hits {K : Type*} [Field K] (e s : Fin 2 → Vec K) (W : Fin 3 → Mat K)
    (h : 2 ≤ (Finset.univ.filter fun k =>
      GSix.test (W k) (e 0) (s 1) ≠ 0 ∧ GSix.test (W k) (e 1) (s 0) = 0).card)
    (hr : 2 ≤ (Finset.univ.filter fun k =>
      GSix.test (W k)ᵀ (s 0) (e 1) ≠ 0 ∧ GSix.test (W k)ᵀ (s 1) (e 0) = 0).card) :
    False := by
  let A := Finset.univ.filter fun k =>
    GSix.test (W k) (e 0) (s 1) ≠ 0 ∧ GSix.test (W k) (e 1) (s 0) = 0
  let B := Finset.univ.filter fun k =>
    GSix.test (W k)ᵀ (s 0) (e 1) ≠ 0 ∧ GSix.test (W k)ᵀ (s 1) (e 0) = 0
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k ha hb
    apply (Finset.mem_filter.mp ha).2.1
    simpa only [GSix.test_transpose] using (Finset.mem_filter.mp hb).2.2
  have hc := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hc
  change 2 ≤ A.card at h
  change 2 ≤ B.card at hr
  omega

#print axioms mixed_two_hits
#print axioms intersect_hits
end R21.Outside
