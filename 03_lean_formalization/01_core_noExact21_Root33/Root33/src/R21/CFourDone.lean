import R21.CAlt

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

theorem SliceCover.missing_left [IsAlgClosed K] (h : SliceCover U V W T J)
    (hd : finrank K T = 4) (hn : ¬CornerFour T)
    (B : Mat K) (hb : B ≠ 0) (hz : ∀ X ∈ T, B * X = 0) : 12 ≤ J.card := by
  by_cases he : OneRead T
  · obtain ⟨S,v,P,hs,h3,hv,hp,hne⟩ := he
    exact h.four_with_read S hs v hv P hp hne h3
  obtain ⟨F,hf,hcol⟩ := common_plane hb hz
  exact h.plane_lower hd F hf hcol (no_read_two hd he (plane_no_null hd hn F hf hcol))

theorem four_lower [IsAlgClosed K] (D : Submodule K (Mat K)) : FourLower D := by
  intro T _ hd hn A B C S h
  by_cases hs : FullSides T
  · exact h.full_four hd hs
  unfold FullSides at hs
  rcases not_and_or.mp hs with hl|hr
  · push Not at hl
    obtain ⟨P,hp,hne⟩ := hl
    exact h.missing_left hd hn P hne hp
  · push Not at hr
    obtain ⟨P,hp,hne⟩ := hr
    have hnt : ¬CornerFour (transposeSpace T) := fun he =>
      hn (by simpa only [trans_twice] using he.dual)
    apply h.dual.missing_left ((trans_dim T).trans hd) hnt Pᵀ (by simpa using hne)
    intro X hx
    have he := congrArg Matrix.transpose (hp Xᵀ hx)
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using he

theorem SliceCover.five_min [IsAlgClosed K] (h : SliceCover U V W T J)
    (hd : finrank K T = 5) : 13 ≤ J.card :=
  h.five_lower hd (four_lower T)

theorem Exact21.eight_bound (h : Exact21 U V W) (E : Submodule K (Mat K))
    (hd : finrank K E = 4) (I : Finset (Fin 21)) (hi : ∀ i ∈ I, U i ∈ E) : I.card ≤ 8 := by
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨F,hf,hm⟩ := map_space_four f E hd
  exact (h.extend f).four_le_eight F hf (four_lower _) I (fun i hii => hm _ (hi i hii))

def CapEight (U : Terms K) : Prop :=
  ∀ E : Submodule K (Mat K), finrank K E = 4 →
    ∀ I : Finset (Fin 21), (∀ i ∈ I, U i ∈ E) → I.card ≤ 8

theorem Exact21.sixEight (h : Exact21 U V W) :
    CapEight U ∧ CapEight V ∧ CapEight W ∧ CapEight (fun i => (U i)ᵀ) ∧
    CapEight (fun i => (V i)ᵀ) ∧ CapEight (fun i => (W i)ᵀ) :=
  ⟨h.eight_bound,h.cyclic.eight_bound,h.cyclic.cyclic.eight_bound,
    h.reflect.cyclic.eight_bound,h.reflect.eight_bound,h.reflect.cyclic.cyclic.eight_bound⟩

def LastEight (U V W : Terms K) (E : Submodule K (Mat K)) (I : Finset (Fin 21)) : Prop :=
  RemainingEight U V W E I ∧ NoCorner (sliceSpace E) ∧ FiveGap (sliceSpace E)

theorem Exact21.last_eight [IsAlgClosed K] (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hd : finrank K E = 4)
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E) :
    LastEight U V W E I := by
  obtain ⟨hr,hn,hread⟩ := h.open_eight E hd I hi he
  have h4 := four_lower (sliceSpace E)
  have hs : AllReads (sliceSpace E) := hread h4
  obtain ⟨_,h13,hcov⟩ := h.eight_to_thirteen E hd I hi he
  exact ⟨hr,hn,h4,hs,allReads_full hs,hcov.no_rows h13 hs⟩

theorem Exact21.cap_iff_no_last [IsAlgClosed K] (h : Exact21 U V W) :
    CapFour U ↔ ¬ ∃ E I, LastEight U V W E I := by
  constructor
  · rintro hc ⟨E,I,hr,_⟩
    exact h.capFour_iff_no_remaining.mp hc ⟨E,I,hr⟩
  · intro hn
    apply h.capFour_iff.mpr
    rintro ⟨E,I,hd,hi,he,_⟩
    exact hn ⟨E,I,h.last_eight E hd I hi he⟩

theorem Exact21.cap_of_no_last (h : Exact21 U V W)
    (hn : ¬ ∃ E I, LastEight (extendTerms (algebraMap K (AlgebraicClosure K)) U)
      (extendTerms (algebraMap K (AlgebraicClosure K)) V)
      (extendTerms (algebraMap K (AlgebraicClosure K)) W) E I) : CapFour U :=
  CapFour.descend (algebraMap K (AlgebraicClosure K))
    ((h.extend (algebraMap K (AlgebraicClosure K))).cap_iff_no_last.mpr hn)

end R21
