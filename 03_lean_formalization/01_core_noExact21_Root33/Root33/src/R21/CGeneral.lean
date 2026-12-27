import R21.CBlock
import R21.COrbit

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def axisImage (X : Fin 5 → Mat K) (b : Fin 3) : Submodule K (Fin 3 → K) :=
  Submodule.span K (Set.range fun k => (X k).transpose b)

def offSpace (X : Fin 5 → Mat K) (s : Fin 10) : Submodule K (Mat K) :=
  Submodule.span K (X '' {k | Outside s k})

theorem SliceCover.axis_cost (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (b : Fin 3) (S : Finset (Fin 21)) (hs : S ⊆ J)
    (hz : ∀ i ∈ J, i ∉ S → ∀ a, W i a b = 0) :
    3 * finrank K (axisImage X b) ≤ S.card := by
  let M : Fin 21 → Mat K := fun i => (V i).transpose
  let H := Submodule.span K (Set.range fun i : S => M i)
  have he (a : Fin 3) (v : Fin 3 → K) (hv : v ∈ axisImage X b) :
      vecMulVec (Pi.single a 1) v ∈ H := by
    have hm : axisImage X b ≤ H.comap (vecMulVecBilin K K (Pi.single a 1)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change vecMulVec (Pi.single a 1) ((X k).transpose b) ∈ H
      have heq : vecMulVec (Pi.single a 1) ((X k).transpose b) =
          ∑ i ∈ S, (trace (U i * X k) * W i a b) • M i := by
        ext c d
        have e := congrArg (fun B : Matrix CopyIndex CopyIndex K => B (d,c) (b,a))
          (h.copies_eq _ (hX k))
        simp only [copies, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          vecMulVec, copyLeft, copyRight] at e
        rw [Finset.sum_subset hs (by
          intro i hi hi'
          rw [hz i hi hi' a,mul_zero,zero_smul])]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M, Matrix.transpose_apply]
        refine Eq.trans ?_ (e.trans ?_)
        · simp [vecMulVec,Pi.single_apply]
        · apply Finset.sum_congr rfl
          intro i _
          ring
      rw [heq]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    exact hm hv
  have hsub : matricesInto (S := Fin 3) (axisImage X b) ≤ H := by
    rintro _ ⟨v,rfl⟩
    have e : rowsInclusion (S := Fin 3) (axisImage X b) v =
        ∑ a, vecMulVec (Pi.single a 1) (v a).val := by
      ext i j
      change (v i).val j = (∑ a, vecMulVec (Pi.single a 1) (v a).val) i j
      simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => he a _ (v a).property
  have hd : finrank K H ≤ Fintype.card S :=
    finrank_range_le_card (R := K) (fun i : S => M i)
  simpa only [finrank_matricesInto, Fintype.card_fin, Fintype.card_coe] using
    (Submodule.finrank_mono hsub).trans hd

theorem SliceCover.exclude_axis_general (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D)
    (hc : J.card = 13) (hr : 26 ≤ (koszul X).rank)
    (s : Fin 10) (b : Fin 3) (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (hp : 2 ≤ finrank K (axisImage X b)) (hd : 3 ≤ finrank K (offSpace X s)) :
    False := by
  classical
  let S := J.filter (fun i => ∃ a, W i a b ≠ 0)
  have hs : S ⊆ J := Finset.filter_subset _ _
  have h6 := h.axis_cost X hX b S hs (by
    intro i hi hn a
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hi,a,hne⟩))
  have hf : offSpace X s ≤ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,_,rfl⟩
    exact hX k
  have hv (i : Fin 21) (hi : i ∈ S) : offSpace X s ≤ (slicePair (U i)).ker := by
    obtain ⟨hj,a,ha⟩ := Finset.mem_filter.mp hi
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    change trace (X k * U i) = 0
    rw [trace_mul_comm]
    exact (mul_eq_zero.mp (h.outside_vanish X hX hc hr s b hz i hj a k hk)).resolve_right ha
  have hh : SliceCover U V W (offSpace X s) (J \ S) := by
    intro A hA B
    rw [h A (hf hA) B]
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i hi hn
    have hsi : i ∈ S := by
      by_contra hnot
      exact hn (Finset.mem_sdiff.mpr ⟨hi,hnot⟩)
    have he : trace (A * U i) = 0 := hv i hsi hA
    rw [trace_mul_comm,he,zero_mul,zero_smul]
  have h9 := hh.three_lower hd
  rw [Finset.card_sdiff_of_subset hs] at h9
  omega

end R21
