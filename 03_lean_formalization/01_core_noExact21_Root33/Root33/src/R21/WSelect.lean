import R21.WLong
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

def NoRankTwo (d : Full K) (η : Col K) : Prop :=
  ∀ w ∈ D d η, finrank K (Part (M d η) w) ≠ 2

def UniqueWord (d : Full K) (η : Col K) : Prop :=
  ∀ w ∈ D d η, ∀ v ∈ D d η, IsPointWord (M d η) w → IsPointWord (M d η) v → v ∈ K ∙ w

theorem Five.dimM (h : Five d η) : finrank K (M d η) = 3 := by
  have ht := finrank_coordinateHyperplane_add_one η h.good.1
  rw [Fintype.card_fin] at ht
  have hi : finrank K (coordinateHyperplane η) = 2 := by omega
  simpa only [Fintype.card_fin,hi] using d.finrank_alphaOn (coordinateHyperplane η)

theorem Five.rank_or_word (h : Five d η) (hn : NoRankTwo d η)
    (w : Word K) (hw : w ∈ D d η) (hw0 : w ≠ 0) :
    finrank K (Part (M d η) w) = 3 ∨ IsPointWord (M d η) w := by
  have hupper := Submodule.finrank_map_le (LinearMap.mulRight K w) (M d η)
  rw [h.dimM] at hupper
  have hne := hn w hw
  have hb : w ∈ Part (M d η) w := ⟨1,h.one,one_mul w⟩
  have hle : K ∙ w ≤ Part (M d η) w := by rw [Submodule.span_singleton_le_iff_mem];exact hb
  by_cases ht : finrank K (Part (M d η) w) = 3
  · exact Or.inl ht
  have hh : finrank K (Part (M d η) w) ≤ 3 := hupper
  have hr1 : finrank K (Part (M d η) w) ≤ 1 := by omega
  have he := Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (by rw [finrank_span_singleton hw0];exact hr1))
  right
  refine ⟨hw0,?_⟩
  intro m hm
  have hmem : m*w ∈ Part (M d η) w := ⟨m,hm,rfl⟩
  rw [← he] at hmem
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨a,ha.symm⟩

theorem Five.select [Infinite K] (h : Five d η) (hn : NoRankTwo d η)
    (hu : UniqueWord d η) :
    ∃ i, Nonempty (Slice (M d η) (D d η) i) ∧
      (Regular (M d η) (D d η) ∨ ∃ w ∈ D d η, IsPointWord (M d η) w ∧ w i ≠ 0) := by
  have start (i : Fin 21) (hi : Active (D d η) i) (hr : Regular (M d η) (cut (D d η) i)) :
      Nonempty (Slice (M d η) (D d η) i) := by
    obtain ⟨p⟩ := pivot h.one h.dimM h.dimD h.dimE i hi hr
    exact ⟨⟨p,h.one,h.dimM,h.dimD,h.dimE,hi,hr⟩⟩
  by_cases hr : Regular (M d η) (D d η)
  · obtain ⟨w,hw,h0⟩ := (D d η).ne_bot_iff.mp (by
      intro hz;have hh := h.dimD;rw [hz,finrank_bot] at hh;omega)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    exact ⟨i,start i ⟨w,hw,hi⟩ (fun b hb => hr b hb.1),Or.inl hr⟩
  · unfold Regular at hr
    push Not at hr
    obtain ⟨w,hw,h0,hw3⟩ := hr
    have hp := (h.rank_or_word hn w hw h0).resolve_left hw3
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    change w i ≠ 0 at hi
    refine ⟨i,start i ⟨w,hw,hi⟩ ?_,Or.inr ⟨w,hw,hp,hi⟩⟩
    intro v hv hv0
    rcases h.rank_or_word hn v hv.1 hv0 with h3|hp'
    · exact h3
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (hu w hw v hv.1 hp hp')
    have ha : a = 0 := (mul_eq_zero.mp (show a * w i = 0 from hv.2)).resolve_right hi
    exact False.elim (hv0 (by rw [ha,zero_smul]))

end R21.W
