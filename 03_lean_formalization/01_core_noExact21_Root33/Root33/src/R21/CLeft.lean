import R21.CDual

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

abbrev Middle (X : Fin 5 → Mat K) (U : Terms K) (J : Finset (Fin 21)) :=
  ∀ i : J, (wedgeTwo (weights X (U i))).range

def reconstruct (X : Fin 5 → Mat K) (U V : Terms K) (J : Finset (Fin 21)) :
    Middle X U J →ₗ[K] Three K where
  toFun y := ∑ i : J, writeCopy (V i) (y i).val
  map_add' := by intro x y; simp [Finset.sum_add_distrib]
  map_smul' := by intro c y; simp [Finset.smul_sum]

theorem reconstruct_one (X : Fin 5 → Mat K) (U V : Terms K) (J : Finset (Fin 21))
    (i : J) (t : Fin 10) (b : Fin 3) (z : (wedgeTwo (weights X (U i))).range)
    (hz : z.val t ≠ 0) :
    V i b ∈ (reconstruct X U V J).range.map (rowTest K t b) := by
  classical
  let y : Middle X U J := Pi.single i z
  have he : reconstruct X U V J y = writeCopy (V i) z.val := by
    change (∑ j : J, writeCopy (V j) (y j).val) = _
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hne
      simp [y,Pi.single_eq_of_ne hne]
    · simp
  have hm : z.val t • V i b ∈ (reconstruct X U V J).range.map (rowTest K t b) := by
    refine ⟨_,⟨y,rfl⟩,?_⟩
    rw [he]
    funext a
    change V i b a * z.val t = z.val t * V i b a
    exact mul_comm _ _
  have hv := Submodule.smul_mem _ (z.val t)⁻¹ hm
  rwa [inv_smul_smul₀ hz] at hv

theorem SliceCover.left_margin (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D) (hc : J.card = 13)
    (t : Fin 10) (b : Fin 3) (hz : ∀ k, Outside (opposite t) k → ∀ d, X k b d = 0)
    (hd : 3 ≤ finrank K (offSpace (fun k => (X k)ᵀ) (opposite t)))
    (hp : 2 ≤ finrank K (axisImage (fun k => (X k)ᵀ) b)) :
    2 ≤ finrank K ((reconstruct X U V J).range.map (rowTest K t b)) := by
  classical
  let T := J.filter fun i => ∃ k, Outside (opposite t) k ∧ trace (U i * X k) ≠ 0
  have ht : T ⊆ J := Finset.filter_subset _ _
  have hm (k) : (X k)ᵀ ∈ transposeSpace D := by
    change ((X k)ᵀ)ᵀ ∈ D
    rw [Matrix.transpose_transpose]
    exact hX k
  have h2 := h.dual.outside_two (fun k => (X k)ᵀ) hm hc (opposite t) b hz hd hp T ht (by
    intro i hi hn k hk
    change trace ((U i)ᵀ * (X k)ᵀ) = 0
    rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hi,k,hk,hne⟩))
  refine h2.trans (Submodule.finrank_mono ?_)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨hi,k,hk,hne⟩ := Finset.mem_filter.mp i.property
  obtain ⟨z,hz'⟩ := wedge_visible (weights X (U i)) t k hk hne
  exact reconstruct_one X U V J ⟨i,hi⟩ t b z hz'

end R21
