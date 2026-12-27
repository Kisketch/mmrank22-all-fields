import R21.GCompressedRow
set_option autoImplicit false
open Matrix MMRank Module
open scoped Classical BigOperators
namespace D4R21

theorem fixed_rows_independent {K : Type*} [Field K]
    (r s : Fin 3 → K) (hrs : LinearIndependent K ![r,s])
    (X Y : Matrix (Fin 3) (Fin 3) K) (hx : X ≠ 0) (hy : Y ≠ 0)
    (hX : X ∈ matricesInto (S := Fin 3) (Submodule.span K {r}))
    (hY : Y ∈ matricesInto (S := Fin 3) (Submodule.span K {s})) :
    LinearIndependent K ![X,Y] := by
  rw [linearIndependent_fin2]
  refine ⟨hy,?_⟩
  intro c hc
  change c • Y = X at hc
  have hXs : X ∈ matricesInto (S := Fin 3) (Submodule.span K {s}) :=
    hc ▸ (matricesInto (S := Fin 3) (Submodule.span K {s})).smul_mem c hY
  apply hx
  ext i j
  have hrange : X i ∈ X.vecMulLinear.range := by
    rw [range_vecMulLinear]
    exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ _).mp hX hrange)
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp ((mem_matricesInto _ _).mp hXs hrange)
  have h0 : u = 0 := by
    by_contra hn
    rw [linearIndependent_fin2] at hrs
    apply hrs.2 (u⁻¹ * v)
    change (u⁻¹ * v) • s = r
    rw [mul_smul, hv, ← hu, inv_smul_smul₀ hn]
  rw [h0,zero_smul] at hu
  exact congrFun hu.symm j

theorem mixed_ratios_not_two {K J : Type*} [Field K] [Fintype J]
    (a b l : J → K) (V : J → Matrix (Fin 3) (Fin 3) K)
    (hrel : (∑ i, l i • V i) = 0)
    (hs : ∀ i, l i ≠ 0 → a i ≠ 0 ∧ b i ≠ 0)
    (hxy : LinearIndependent K ![∑ i, (l i * (a i / b i)) • V i,
                                 ∑ i, (l i * (b i / a i)) • V i]) :
    ∀ c d : K, ¬ ∀ i, l i ≠ 0 → a i / b i = c ∨ a i / b i = d := by
  intro c d h
  rw [linearIndependent_fin2] at hxy
  apply hxy.2 (-(c*d))
  change -(c*d) • (∑ i, (l i * (b i / a i)) • V i) =
    ∑ i, (l i * (a i / b i)) • V i
  have hsub :
      (∑ i, (l i * (a i / b i)) • V i) =
        (c+d) • (∑ i, l i • V i) - (c*d) • (∑ i, (l i * (b i / a i)) • V i) := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul,smul_smul,← sub_smul]
    by_cases hl : l i = 0
    · simp [hl]
    obtain ⟨ha,hb⟩ := hs i hl
    congr 1
    rcases h i hl with eq|eq
    · rw [← eq]; field_simp; ring
    · rw [← eq]; field_simp; ring
  rw [hsub,hrel,smul_zero,zero_sub,neg_smul]

#print axioms fixed_rows_independent
#print axioms mixed_ratios_not_two
end D4R21
