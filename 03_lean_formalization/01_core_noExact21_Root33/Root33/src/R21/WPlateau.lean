import R21.WClosed
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)} {i : J}

namespace Slice
variable (s : Slice B H i)

noncomputable def seqSpan (n : ℕ) : Submodule K (J → K) :=
  Submodule.span K (Set.range (fun a : Fin n => s.moment a.val))

theorem term {k n : ℕ} (hk : k < n) : s.moment k ∈ s.seqSpan n :=
  Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩

theorem mono {n k : ℕ} (hn : n ≤ k) : s.seqSpan n ≤ s.seqSpan k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact s.term (a.isLt.trans_le hn)

theorem stable {n : ℕ} (he : s.seqSpan n = s.seqSpan (n+1)) :
    B * s.seqSpan n = s.seqSpan n := by
  let T := s.seqSpan n
  let Z := s.param
  have hZ {w : J → K} (hw : w ∈ T) : Z * w ∈ T := by
    change w ∈ Submodule.span K (Set.range (fun a : Fin n => s.moment a.val)) at hw
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨a,rfl⟩ := h
      have hnext : Z * s.moment a.val = s.moment (a.val+1) := by
        funext j
        simp only [Pencil.moment,Z,Pi.mul_apply,pow_succ]
        ring
      rw [hnext]
      unfold T
      rw [he]
      exact s.term (by omega)
    | zero => rw [mul_zero];exact T.zero_mem
    | add a b _ _ ha hb => rw [mul_add];exact T.add_mem ha hb
    | smul k a _ ha => rw [mul_smul_comm];exact T.smul_mem _ ha
  have hzero (w : J → K) (hw : w ∈ T) (j : J) (hj : ¬ Active (cut H i) j) : w j = 0 := by
    have hl : T ≤ (LinearMap.proj j : (J → K) →ₗ[K] K).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      have hc : s.c j = 0 := by by_contra hh;exact hj ⟨s.c,s.hc,hh⟩
      change s.moment a.val j = 0
      simp [Pencil.moment,hc]
    exact hl hw
  have hle : B * T ≤ Part T s.x := by
    apply Submodule.mul_le.mpr
    intro m hm w hw
    obtain ⟨a,b,c,rfl⟩ := s.rep s.d₃ m hm
    refine ⟨a • w + b • (Z*w) + c • (Z*(Z*w)),T.add_mem
      (T.add_mem (T.smul_mem _ hw) (T.smul_mem _ (hZ hw))) (T.smul_mem _ (hZ (hZ hw))),?_⟩
    change (a • w + b • (Z*w) + c • (Z*(Z*w))) * s.x = _
    funext j
    by_cases hj : Active (cut H i) j
    · obtain ⟨_,hy,hz⟩ := s.values j hj
      simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hy,hz,Z]
      ring
    · simp [hzero w hw j hj]
  have h1 := le_mul_of_one_mem B T s.unit
  have hu := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le (LinearMap.mulRight K s.x) T)
  exact (Submodule.eq_of_le_of_finrank_eq h1 (le_antisymm (Submodule.finrank_mono h1) hu)).symm

theorem plateau (hn : ¬ s.Long) :
    ∃ T : Submodule K (J → K), B * cut H i ≤ T ∧ finrank K T ≤ 5 ∧ B*T = T := by
  have h4 : s.seqSpan 4 = B * cut H i := s.span₄ s.d₃ s.two
  have h45 := s.mono (show 4 ≤ 5 by decide)
  have h56 := s.mono (show 5 ≤ 6 by decide)
  have hu : finrank K (s.seqSpan 6) ≤ 5 := by
    have hb : finrank K (s.seqSpan 6) ≤ 6 := finrank_range_le_card (R := K) _
    by_contra! hf
    apply hn
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change 6 = finrank K (s.seqSpan 6)
    omega
  have hd : finrank K (s.seqSpan 4) = 4 := by rw [h4];exact s.four
  by_cases h : s.seqSpan 4 = s.seqSpan 5
  · exact ⟨s.seqSpan 4,h4.ge,by omega,s.stable h⟩
  have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h45 h)
  have he := Submodule.eq_of_le_of_finrank_eq h56
    (le_antisymm (Submodule.finrank_mono h56) (by omega))
  exact ⟨s.seqSpan 5,h4 ▸ h45,(Submodule.finrank_mono h56).trans hu,s.stable he⟩

end Slice
end R21.W
