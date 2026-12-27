import R21.SPivot

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2.Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W}
  (f : Frame d)

theorem local_one [Infinite K] (i : d.J) : finrank K (f.D i) ≤ 1 := by
  by_contra! hlt
  obtain ⟨u,v,hu,hv,hp,hq,h2,_,h5⟩ := f.double i hlt
  let S := Finset.univ.filter (fun j => f.Q v j ≠ 0)
  have h3 : 3 ≤ S.card := f.support_three i (f.Q v) hq hv
  have hs : S ⊆ f.g i := by
    intro j hj
    by_contra hn
    exact (Finset.mem_filter.mp hj).2 (hq.2 j hn)
  let R := f.g i \ S
  have hh : (f.vary (f.P u)).range ≤ (supportedOn R).map (B d) := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (f.pivot i u v hu hv hp hq h2 y)
    refine ⟨f.mult f.l y (f.P u) - c • f.P u,?_,?_⟩
    · intro j hj
      by_cases hm : j ∈ f.g i
      · have hjS : j ∈ S := by
          by_contra hne
          exact hj (Finset.mem_sdiff.mpr ⟨hm,hne⟩)
        have hne := (Finset.mem_filter.mp hjS).2
        let a := ((form f.x (U j) f.y)⁻¹ * form f.l (U j) y)
        have he : c * f.Q v j = a * f.Q v j := congrFun hc j
        change a * f.P u j - c * f.P u j = 0
        rw [mul_right_cancel₀ hne he,sub_self]
      · have hz := hp.2 j hm
        change _ * f.P u j - c * f.P u j = 0
        rw [hz,mul_zero,mul_zero,sub_zero]
    · rw [map_sub,map_smul,show B d (f.P u) = 0 from hp.1.1,smul_zero,sub_zero]
      rfl
  have he := (Submodule.finrank_mono hh).trans (Submodule.finrank_map_le _ _)
  rw [f.p_range u hu,support_dim] at he
  unfold R at he
  rw [Finset.card_sdiff_of_subset hs] at he
  omega

theorem local_price [Infinite K] (i : d.J) (hn : f.D i ≠ ⊥) :
    3 ≤ (f.g i).card ∧ ((f.g i).card ≤ 3 → finrank K (f.H i) ≤ 2) := by
  have hp : finrank K (f.D i) ≠ 0 := fun h => hn (Submodule.finrank_eq_zero.mp h)
  have hg := (f.block_dims i).1
  have hr : 1 < finrank K (f.H i) := lt_of_not_ge (fun h => hn (f.rank_small i h))
  omega

theorem small_unique [Infinite K] (i j : d.J) (hi : f.D i ≠ ⊥) (hj : f.D j ≠ ⊥)
    (hci : (f.g i).card ≤ 3) (hcj : (f.g j).card ≤ 3) : f.a j = f.a i := by
  obtain ⟨E,hE,hweak⟩ := f.weak_line
  have he (t : d.J) (hn : f.D t ≠ ⊥) (hc : (f.g t).card ≤ 3) : f.D t = E := by
    have hle : f.D t ≤ E := by
      rw [f.DZ]
      exact hweak t ((f.local_price t hn).2 hc)
    have hp : finrank K (f.D t) ≠ 0 := fun h => hn (Submodule.finrank_eq_zero.mp h)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨v,hv,h0⟩ := (f.D i).ne_bot_iff.mp hi
  have hw : v ∈ f.D j := (he j hj hcj).symm ▸ ((he i hi hci) ▸ hv : v ∈ E)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h0
  have hm (t : d.J) (h : v ∈ f.D t) : f.a r = f.a t := by
    apply (mem_stableGroup _ _ _).mp
    by_contra hne
    exact hr (h.2 r hne)
  exact (hm j hw).symm.trans (hm i hv)

end R21.S2.Frame
