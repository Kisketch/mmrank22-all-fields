import R21.D0Two
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0

theorem small_product_space {K J : Type*} [Field K] [Fintype J]
    (s : Set J) (X Y : J → K) (B : Set J)
    (A : Submodule K (J → K)) (n : ℕ)
    (hn : n ≤ 1) (hd : finrank K A ≤ n) (hb : B.ncard ≤ n)
    (hX : ∀ i ∈ s, X i = 0 → i ∈ B)
    (hB : ∀ i ∈ B, X i = 0 ∧ ∃ z ∈ A, z i ≠ 0) :
    ∃ L : Submodule K (J → K), finrank K L ≤ n ∧
      ∀ u v : J → K, coordinateProjection K s (u * Y) ∈ A →
        coordinateProjection K s (X * v) ∈ A →
        (∀ i ∈ s, Y i = 0 → v i = 0) →
        coordinateProjection K s (u * v) ∈ L := by
  by_cases hne : B.Nonempty
  · obtain ⟨j,hj⟩ := hne
    obtain ⟨hj0,z,hz,hzj⟩ := hB j hj
    let L := coordinateSection K (⊤ : Submodule K (J → K)) B
    refine ⟨L,(section_bound B).trans hb,?_⟩
    intro u v _ hv _
    have h0 : coordinateProjection K s (X * v) = 0 := by
      have h := vanishing_line A j hz hzj (A.zero_mem) rfl (by omega)
        (Or.inl (by omega)) _ hv (by by_cases h : j ∈ s <;> simp [h,hj0])
      simpa using h
    apply mem_coordinateSection.mpr
    refine ⟨Submodule.mem_top,?_⟩
    intro i hi
    by_cases h : i ∈ s
    · have hw : X i * v i = 0 := by simpa [h] using congrFun h0 i
      have hvi := (mul_eq_zero.mp hw).resolve_left (fun hz => hi (hX i h hz))
      simp [h,hvi]
    · simp [h]
  · let d : J → K := fun i => (X i * Y i)⁻¹
    let L := (A * A : Submodule K (J → K)).map (LinearMap.mulLeft K d)
    have hdim : finrank K L ≤ n := by
      have hle : finrank K L ≤ finrank K (A * A : Submodule K (J → K)) :=
        Submodule.finrank_map_le _ _
      have hh := square_budget n A hd
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl|rfl <;> omega
    refine ⟨L,hdim,?_⟩
    intro u v hu hv hv0
    refine ⟨_,Submodule.mul_mem_mul hu hv,?_⟩
    funext i
    change d i * ((coordinateProjection K s (u * Y) * coordinateProjection K s (X * v)) i) = _
    by_cases h : i ∈ s
    · have hxi : X i ≠ 0 := fun hi => hne ⟨i,hX i h hi⟩
      by_cases hy : Y i = 0
      · simp [h,hy,hv0 i h hy]
      · simp only [coordinateProjection_apply,Set.indicator_of_mem h,Pi.mul_apply,d]
        field_simp
    · simp [h]

#print axioms small_product_space
end Kernel21.D0
