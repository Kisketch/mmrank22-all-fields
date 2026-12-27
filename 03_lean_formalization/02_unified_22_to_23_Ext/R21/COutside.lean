import R21.CRead

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def columnSpanAt (W : Terms K) (T : Finset (Fin 21)) (b : Fin 3) : Submodule K (Fin 3 → K) :=
  Submodule.span K (Set.range fun i : T => (W i).transpose b)

theorem SliceCover.outside_two (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D) (hc : J.card = 13)
    (s : Fin 10) (b : Fin 3) (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (hd : 3 ≤ finrank K (offSpace X s)) (hp : 2 ≤ finrank K (axisImage X b))
    (T : Finset (Fin 21)) (ht : T ⊆ J)
    (hv : ∀ i ∈ J, i ∉ T → ∀ k, Outside s k → trace (U i * X k) = 0) :
    2 ≤ finrank K (columnSpanAt W T b) := by
  classical
  obtain ⟨h9,hzero⟩ := h.off_cost X hX s b hz hd T ht hv
  have hs : J \ T ⊆ J := Finset.sdiff_subset
  have ht' (i) (hi : i ∈ J) (hn : i ∉ J \ T) : i ∈ T := by
    by_contra hx
    exact hn (Finset.mem_sdiff.mpr ⟨hi,hx⟩)
  have h10 : 10 ≤ T.card := by
    by_contra! hn
    have he := h.axis_cost X hX b _ hs (fun i hi hi' => hzero (by omega) i (ht' i hi hi'))
    rw [Finset.card_sdiff_of_subset ht] at he
    omega
  by_contra! hn
  let F := coordinateOrthogonal (columnSpanAt W T b)
  have hf : 2 ≤ finrank K F := by
    unfold F
    rw [finrank_coordinateOrthogonal, Fintype.card_fin]
    omega
  have he := h.bilinear_axis_cost X hX b _ hs F hf (by
    intro i hi hi' y hy
    have hm : (W i).transpose b ∈ columnSpanAt W T b :=
      Submodule.subset_span ⟨⟨i,ht' i hi hi'⟩,rfl⟩
    rw [dotProduct_comm]
    exact hy _ hm)
  rw [Finset.card_sdiff_of_subset ht] at he
  omega

end R21
