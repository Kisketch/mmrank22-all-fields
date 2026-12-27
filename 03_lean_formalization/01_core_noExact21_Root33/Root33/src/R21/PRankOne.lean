import R21.PencilAnchor

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical Matrix
namespace R21.Pure
variable {K : Type*} [Field K]

theorem row_cross (A : Mat K) (k : ProfileCol K) (hk : k ≠ 0)
    (he : A * crossMatrix k = 0) : ∃ x, vecMulVec x k = A := by
  have hh (s : Fin 3) : ∃ b : K, A s = b • k := by
    let r := A s
    have hc : r ⨯₃ k = 0 := by
      have h0 := congrArg (fun T : Mat K ↦ T s 0) he
      have h1 := congrArg (fun T : Mat K ↦ T s 1) he
      have h2 := congrArg (fun T : Mat K ↦ T s 2) he
      change (A * crossMatrix k) s 0 = 0 at h0
      change (A * crossMatrix k) s 1 = 0 at h1
      change (A * crossMatrix k) s 2 = 0 at h2
      rw [Matrix.mul_apply] at h0 h1 h2
      ext j
      fin_cases j
      · simpa [r, crossMatrix, cross_apply, Fin.sum_univ_succ, sub_eq_add_neg] using h0
      · simpa [r, crossMatrix, cross_apply, Fin.sum_univ_succ, sub_eq_add_neg,
          add_comm] using h1
      · simpa [r, crossMatrix, cross_apply, Fin.sum_univ_succ, sub_eq_add_neg] using h2
    apply exists_smul_of_cross_eq_zero k r hk
    rw [← cross_anticomm,hc,neg_zero]
  choose x hx using hh
  exact ⟨x,by ext i j;exact (congrFun (hx i) j).symm⟩

theorem find_rank_one (A B : Mat K)
    (hk : ∀ u, A *ᵥ u = 0 → B *ᵥ u = 0 → u = 0)
    (hab : ∀ a b : K, a • A + b • B = 0 → a = 0 ∧ b = 0)
    (H : Submodule K (Mat K)) (hdim : finrank K H = 4)
    (hA : ∀ M ∈ H, (M * A).IsSymm) (hB : ∀ M ∈ H, (M * B).IsSymm) :
    ∃ (x y : ProfileCol K) (a b : K), x ≠ 0 ∧ y ≠ 0 ∧ vecMulVec x y = a • A + b • B := by
  let f := pairCrossMap A B
  let g := rectangularTraceDual (K := K) (S := Fin 3)
  have hm : (g.comp f).range ≤ H.dualAnnihilator := by
    rintro _ ⟨X, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro M hM
    change trace (M * (A * crossMatrix (fun i ↦ X i 0) + B * crossMatrix (fun i ↦ X i 1))) = 0
    rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_crossMatrix_eq_zero_of_isSymm _ (hA M hM),
      trace_mul_crossMatrix_eq_zero_of_isSymm _ (hB M hM)]
    simp
  have hd : finrank K (g.comp f).range = finrank K f.range := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective g rectangularTraceDual_injective f.range).finrank_eq.symm
  have hr := Submodule.finrank_mono hm
  rw [hd] at hr
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  have hdim' : finrank K (Mat K) = 9 := by simp [Mat,Module.finrank_matrix]
  rw [hdim,hdim'] at hsum
  have hker : f.ker ≠ ⊥ := by
    intro hz
    have hrank := f.finrank_range_add_finrank_ker
    have h6 : finrank K (Matrix (Fin 3) (Fin 2) K) = 6 := by simp [Module.finrank_matrix]
    rw [hz,finrank_bot,h6] at hrank
    have hb : 4 + 6 ≤ 9 := (Nat.add_le_add_left (hrank.symm.le.trans hr) 4).trans hsum.le
    exact (by decide : ¬ 4 + 6 ≤ 9) hb
  obtain ⟨X,hX,hX0⟩ := f.ker.ne_bot_iff.mp hker
  obtain ⟨k,l,hkl⟩ := exists_vecMulVec_of_rank_le_one X
    (pairCrossMap_kernel_rank_le_one A B hk X hX)
  have hne : vecMulVec k l ≠ 0 := hkl.symm ▸ hX0
  obtain ⟨hk0,hl0⟩ := not_or.mp (mt (outerProduct_eq_zero_iff k l).mpr hne)
  have hT : (l 0 • A + l 1 • B) * crossMatrix k = 0 := by
    rw [← pairCrossMap_outer,hkl]
    exact hX
  obtain ⟨x,hx⟩ := row_cross _ k hk0 hT
  refine ⟨x,k,l 0,l 1,?_,hk0,hx⟩
  intro hz
  rw [hz,zero_vecMulVec] at hx
  obtain ⟨h0,h1⟩ := hab _ _ hx.symm
  apply hl0
  funext i
  fin_cases i <;> assumption

#print axioms row_cross
#print axioms find_rank_one
end R21.Pure
