import R21.CTight

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.block_cost (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    {n : ℕ} (p : Fin n → Fin 3) (S : Finset (Fin 21)) (hs : S ⊆ J)
    (hw : ∀ r : Fin n, ∃ k b,
      (∀ d, X k (p d) b = if d = r then 1 else 0) ∧
      ∀ i ∈ J, i ∉ S → ∀ a, trace (U i * X k) * W i a b = 0) :
    n * 3 ≤ S.card := by
  let M : Fin 21 → Matrix (Fin n) (Fin 3) K := fun i => (V i).submatrix p id
  let H := Submodule.span K (Set.range fun i : S => M i)
  have he (r : Fin n) (a : Fin 3) : Matrix.single r a 1 ∈ H := by
    obtain ⟨k,b,hk,hz⟩ := hw r
    have heq : Matrix.single r a 1 = ∑ i ∈ S, (trace (U i * X k) * W i a b) • M i := by
      ext d c
      have e := congrArg (fun B : Matrix CopyIndex CopyIndex K => B (p d,c) (b,a))
        (h.copies_eq _ (hX k))
      simp only [copies, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        vecMulVec, copyLeft, copyRight, hk] at e
      rw [Finset.sum_subset hs (by
        intro i hi hi'
        rw [hz i hi hi' a, zero_smul])]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.submatrix_apply, id_eq]
      refine Eq.trans ?_ (e.trans ?_)
      · by_cases hd : d = r <;> by_cases ha : c = a <;>
          simp [Matrix.single_apply,hd,ha] <;> grind
      · apply Finset.sum_congr rfl
        intro i _
        ring
    rw [heq]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have htop : H = ⊤ := by
    apply top_unique
    intro A _
    have heq : A = ∑ r, ∑ a, (A r a) • Matrix.single r a (1 : K) := by
      ext d c
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [heq]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he r a)
  have hd : finrank K H ≤ Fintype.card S :=
    finrank_range_le_card (R := K) (fun i : S => M i)
  rw [htop] at hd
  simpa [Module.finrank_matrix] using hd

end R21
