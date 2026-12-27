import R21.CExcess

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.bilinear_axis_cost (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (b : Fin 3) (S : Finset (Fin 21)) (hs : S ⊆ J)
    (F : Submodule K (Fin 3 → K)) (hf : 2 ≤ finrank K F)
    (hz : ∀ i ∈ J, i ∉ S → ∀ y ∈ F, y ⬝ᵥ (W i).transpose b = 0) :
    2 * finrank K (axisImage X b) ≤ S.card := by
  classical
  let H := Submodule.span K (Set.range fun i : S => (V i).transpose)
  have hm (y : Fin 3 → K) (hy : y ∈ F) (v : Fin 3 → K) (hv : v ∈ axisImage X b) :
      vecMulVec y v ∈ H := by
    have hl : axisImage X b ≤ H.comap (vecMulVecBilin K K y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change vecMulVec y ((X k).transpose b) ∈ H
      have heq : vecMulVec y ((X k).transpose b) =
          ∑ i ∈ S, (trace (U i * X k) * (y ⬝ᵥ (W i).transpose b)) • (V i).transpose := by
        rw [Finset.sum_subset hs (by intro i hi hi'; rw [hz i hi hi' y hy,mul_zero,zero_smul])]
        ext c d
        have e (a : Fin 3) := congrArg (fun B : Matrix CopyIndex CopyIndex K => B (d,c) (b,a))
          (h.copies_eq _ (hX k))
        have ee := Finset.sum_congr (show (Finset.univ : Finset (Fin 3)) = Finset.univ from rfl)
          (fun a _ => congrArg (fun z : K => y a * z) (e a))
        simp only [copies, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          vecMulVec, copyLeft, copyRight, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, Finset.mul_sum] at ee
        rw [Finset.sum_comm] at ee
        refine Eq.trans ee ?_
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
        apply Finset.sum_congr rfl
        intro i _
        simp only [dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [heq]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    exact hl hv
  obtain ⟨z,hz'⟩ := exists_linearIndependent_of_le_finrank hf
  let f := F.subtype ∘ z
  have hi : LinearIndependent K f := hz'.map' F.subtype (LinearMap.ker_eq_bot.mpr F.subtype_injective)
  let e : (Fin 2 → axisImage X b) →ₗ[K] Mat K :=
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
