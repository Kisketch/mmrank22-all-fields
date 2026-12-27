import R21.CDelete

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {D : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def vanishAt (D : Submodule K (Mat K)) (v : Fin 3 → K) : Submodule K (Mat K) :=
  (evalOn D v).ker.map D.subtype

theorem vanish_iff (A : Mat K) (v : Fin 3 → K) :
    A ∈ vanishAt D v ↔ A ∈ D ∧ A *ᵥ v = 0 := by
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨B.property,hB⟩
  · rintro ⟨hA,he⟩
    exact ⟨⟨A,hA⟩,he,rfl⟩

theorem eval_vanish_dim (D : Submodule K (Mat K)) (v : Fin 3 → K) :
    finrank K (evalOn D v).range + finrank K (vanishAt D v) = finrank K D := by
  rw [vanishAt,D.finrank_map_subtype_eq]
  exact (evalOn D v).finrank_range_add_finrank_ker

theorem SliceCover.vcost (h : SliceCover U V W D J) (v : Fin 3 → K)
    (S : Finset (Fin 21)) (hs : S ⊆ J)
    (F : Submodule K (Fin 3 → K)) (hf : 2 ≤ finrank K F)
    (hz : ∀ i ∈ J, i ∉ S → ∀ y ∈ F, y ⬝ᵥ (W i *ᵥ v) = 0) :
    2 * finrank K (evalOn D v).range ≤ S.card := by
  classical
  let H := Submodule.span K (Set.range fun i : S => (V i).transpose)
  have hm (y : Fin 3 → K) (hy : y ∈ F) (w : Fin 3 → K) (hw : w ∈ (evalOn D v).range) :
      vecMulVec y w ∈ H := by
    obtain ⟨X,rfl⟩ := hw
    have he := h.left_formula X (vecMulVec v y)
    rw [Matrix.mul_vecMulVec] at he
    have hsub : vecMulVec (X.val *ᵥ v) y ∈ Submodule.span K (Set.range fun i : S => V i) := by
      rw [he]
      apply Submodule.sum_mem
      intro ii _
      let i := ii.val
      have hi : i ∈ J := ii.property
      change (slicePair (U i) X.val * slicePair (W i) (vecMulVec v y)) • V i ∈ _
      by_cases hI : i ∈ S
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hI⟩,rfl⟩)
      · have heq : slicePair (W i) (vecMulVec v y) = 0 := by
          change trace (vecMulVec v y * W i) = 0
          rw [trace_mul_comm,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
          exact hz _ hi hI _ hy
        rw [heq,mul_zero,zero_smul]
        exact Submodule.zero_mem _
    have ht : Submodule.span K (Set.range fun i : S => V i) ≤
        H.comap (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self i)
    have he' : (vecMulVec (X.val *ᵥ v) y)ᵀ ∈ H := ht hsub
    rw [Matrix.transpose_vecMulVec] at he'
    exact he'

  obtain ⟨z,hz'⟩ := exists_linearIndependent_of_le_finrank hf
  let f := F.subtype ∘ z
  have hi : LinearIndependent K f := hz'.map' F.subtype (LinearMap.ker_eq_bot.mpr F.subtype_injective)
  let e : (Fin 2 → (evalOn D v).range) →ₗ[K] Mat K :=
    { toFun := fun x => ∑ j, vecMulVec (f j) (x j).val
      map_add' := by
        intro x y
        ext r c
        simp [Matrix.sum_apply,vecMulVec,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        ext r c
        simp [Matrix.sum_apply,vecMulVec,mul_add,mul_left_comm] }
  have inj : Function.Injective e := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    funext j
    apply Subtype.ext
    funext d
    have h0 : ∑ r, (x r).val d • f r = 0 := by
      funext c
      have he := congrArg (fun M : Mat K => M c d) hx
      simpa [e,Finset.sum_apply,Matrix.sum_apply,vecMulVec,mul_comm] using he
    exact Fintype.linearIndependent_iff.mp hi (fun r => (x r).val d) h0 j
  have hsub : e.range ≤ H := by
    rintro _ ⟨x,rfl⟩
    change (∑ j, vecMulVec (f j) (x j).val) ∈ H
    exact Submodule.sum_mem _ fun j _ => hm (f j) (z j).property (x j).val (x j).property
  have hd : finrank K H ≤ Fintype.card S :=
    finrank_range_le_card (R := K) (fun i : S => (V i).transpose)
  have hdim := (Submodule.finrank_mono hsub).trans hd
  rw [LinearMap.finrank_range_of_inj inj] at hdim
  simpa [Module.finrank_pi_fintype] using hdim

end R21
