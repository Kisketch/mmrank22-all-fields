import R21.CSym

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem SliceCover.left_formula (h : SliceCover U V W T J) (X : T) (M : Mat K) :
    X.val * M = ∑ i : J, (slicePair (U i) X.val * slicePair (W i) M) • V i := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  rw [← Matrix.mul_assoc,h _ X.property A,Matrix.sum_mul,Matrix.trace_sum,Matrix.mul_sum,
    Matrix.trace_sum,← Finset.sum_attach J]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
  change trace (U i * X.val) * trace (V i * A) * trace (W i * M) =
    trace (X.val * U i) * trace (M * W i) * trace (A * V i)
  rw [trace_mul_comm (U i),trace_mul_comm (V i),trace_mul_comm (W i)]
  ring

theorem dual_dim_aux {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A : Submodule K M) : finrank K (Module.Dual K A) = finrank K A := by
  rw [Subspace.dual_finrank_eq]

theorem SliceCover.plane_lower [IsAlgClosed K] (h : SliceCover U V W T J)
    (hd : finrank K T = 4)
    (F : Submodule K (Fin 3 → K)) (hf : finrank K F = 2)
    (hcol : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F)
    (hev : ∀ v : Fin 3 → K, v ≠ 0 → 2 ≤ finrank K (evalOn T v).range) : 12 ≤ J.card := by
  classical
  let u (i : J) := (slicePair (U i)).domRestrict T
  have hex (i : J) : ∃ L : Submodule K T, finrank K L = 3 ∧
      ∀ x y : T, u i x • y - u i y • x ∈ L := by
    have aux : ∃ f : Module.Dual K T, f ≠ 0 ∧ (u i = f ∨ u i = 0) := by
      by_cases hi : u i = 0
      · have : Nontrivial (Module.Dual K T) := Module.nontrivial_of_finrank_pos (by
          rw [Subspace.dual_finrank_eq,hd]; decide)
        obtain ⟨f,hf'⟩ := exists_ne (0 : Module.Dual K T)
        exact ⟨f,hf',Or.inr hi⟩
      · exact ⟨u i,hi,Or.inl rfl⟩
    obtain ⟨f,hf',hu⟩ := aux
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hf'
    refine ⟨f.ker,by omega,?_⟩
    intro x y
    rcases hu with he|he <;> simp [he,mul_comm]
  choose L hL hl using hex
  let g : (T →ₗ[K] Mat K) →ₗ[K] (∀ i : J, Module.Dual K (L i)) :=
    { toFun := fun A i => ((slicePair (W i)).comp A).domRestrict (L i)
      map_add' := by
        intro A B
        funext i
        apply LinearMap.ext
        intro x
        exact map_add (slicePair (W i)) (A x.val) (B x.val)
      map_smul' := by
        intro c A
        funext i
        apply LinearMap.ext
        intro x
        exact map_smul (slicePair (W i)) c (A x.val) }
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro A hA
    have he (X Y : T) : X.val * A Y = Y.val * A X := by
      rw [h.left_formula X,h.left_formula Y]
      apply Finset.sum_congr rfl
      intro i _
      have hh := DFunLike.congr_fun (congrFun hA i) (⟨_,hl i X Y⟩ : L i)
      change slicePair (W i) (A (u i X • Y - u i Y • X)) = 0 at hh
      rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul] at hh
      exact congrArg (fun c : K => c • V i) (sub_eq_zero.mp hh)
    apply LinearMap.ext
    intro X
    ext r c
    let f : T →ₗ[K] (Fin 3 → K) :=
      { toFun := fun Z i => A Z i c
        map_add' := by intro Y Z; funext i; simp
        map_smul' := by intro k Z; funext i; simp }
    have hz := plane_sym_zero hd F hf hcol hev f (by
      intro Y Z
      funext i
      exact congrArg (fun M : Mat K => M i c) (he Y Z))
    exact congrArg (fun b : T →ₗ[K] (Fin 3 → K) => b X r) hz
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_linearMap,hd,show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix],
    Module.finrank_pi_fintype] at hb
  have he (i : J) : finrank K (Module.Dual K (L i)) = 3 := by
    exact (dual_dim_aux (L i)).trans (hL i)
  have hu : (∑ i : J, finrank K (Module.Dual K (L i))) = J.card * 3 := by simp [he]
  have hh : 4 * 9 ≤ J.card * 3 := hb.trans_eq hu
  omega

end R21
