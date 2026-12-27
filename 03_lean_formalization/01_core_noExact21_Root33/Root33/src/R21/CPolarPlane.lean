import R21.CPointLine

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {D : Submodule K (Mat K)}
  {x y : Fin 3 → Fin 3 → K}

theorem two_hyperplanes (a b : Fin 3 → K) (ha : a ≠ 0) (hb : b ∉ K ∙ a) :
    coordinateHyperplane a ⊔ coordinateHyperplane b = ⊤ := by
  have hb' : b ≠ 0 := by intro h; apply hb; rw [h]; exact Submodule.zero_mem _
  have hf := finrank_coordinateHyperplane_add_one _ ha
  have hg := finrank_coordinateHyperplane_add_one _ hb'
  rw [Fintype.card_fin] at hf hg
  have hne : coordinateHyperplane a ≠ coordinateHyperplane b := by
    intro he
    have hn : coordinateHyperplane a ≠ ⊥ := by intro hz; rw [hz,finrank_bot] at hf; omega
    obtain ⟨w,hw,hw0⟩ := (coordinateHyperplane a).ne_bot_iff.mp hn
    have hl : coordinateHyperplane a ≤ K ∙ w :=
      fun z hz => perp_line a b w ha hb hw0 hw (he ▸ hw : w ∈ coordinateHyperplane b)
        z hz (he ▸ hz : z ∈ coordinateHyperplane b)
    have hu := Submodule.finrank_mono hl
    rw [finrank_span_singleton hw0] at hu
    omega
  have hlt : coordinateHyperplane a < coordinateHyperplane a ⊔ coordinateHyperplane b :=
    lt_of_le_of_ne le_sup_left (by
      intro he
      have hi : coordinateHyperplane b ≤ coordinateHyperplane a := he.symm ▸
        (show coordinateHyperplane b ≤ coordinateHyperplane a ⊔ coordinateHyperplane b from le_sup_right)
      exact hne (Submodule.eq_of_le_of_finrank_eq hi (by omega)).symm)
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  apply Submodule.eq_top_of_finrank_eq
  have hd := (coordinateHyperplane a ⊔ coordinateHyperplane b).finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd ⊢
  omega

theorem PolarTriple.dependent (h : PolarTriple D x y) (hd : finrank K D = 5)
    (hn : ¬WholeRow D) : ¬LinearIndependent K x := by
  intro hx
  obtain ⟨w,hw,hz⟩ := h.kernel_witness hd hx
  have hsub := sup_le (h.line_in hx w hw hz 0) (h.line_in hx w hw hz 1)
  rw [two_hyperplanes _ _ (h.1 0).1 (h.2.1 0 1 (by decide))] at hsub
  exact hn ⟨w,hw,fun q => hsub Submodule.mem_top⟩

theorem plane_combo (hs : Separate x) (hn : ∀ i, x i ≠ 0) (hd : ¬LinearIndependent K x) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ x 0 = a • x 1 + b • x 2 := by
  let f : Fin 2 → Fin 3 → K := fun j => x j.succ
  have hi : LinearIndependent K f := by
    rw [linearIndependent_fin2]
    refine ⟨hn 2,?_⟩
    intro c hc
    exact hs 2 1 (by decide) (Submodule.mem_span_singleton.mpr ⟨c,hc⟩)
  have hm : x 0 ∈ Submodule.span K (Set.range f) := by
    by_contra h
    apply hd
    rw [linearIndependent_finSucc]
    exact ⟨hi,h⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  have he : x 0 = a 0 • x 1 + a 1 • x 2 := by
    simpa [f,Fin.sum_univ_succ] using ha.symm
  refine ⟨a 0,a 1,?_,?_,he⟩
  · intro hz
    rw [hz,zero_smul,zero_add] at he
    exact hs 2 0 (by decide) (Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩)
  · intro hz
    rw [hz,zero_smul,add_zero] at he
    exact hs 1 0 (by decide) (Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩)

theorem plane_frame (hs : Separate x) (hn : ∀ i, x i ≠ 0) (hd : ¬LinearIndependent K x) :
    ∃ (P : (Mat K)ˣ) (a b : K),
      (P : Mat K) *ᵥ (a • x 1) = Pi.single 0 1 ∧
      (P : Mat K) *ᵥ (b • x 2) = Pi.single 1 1 ∧
      (P : Mat K) *ᵥ x 0 = Pi.single 0 1 + Pi.single 1 1 := by
  obtain ⟨a,b,ha,hb,he⟩ := plane_combo hs hn hd
  let f : Fin 2 → Fin 3 → K := ![a • x 1,b • x 2]
  have hf : LinearIndependent K f := by
    rw [linearIndependent_fin2]
    refine ⟨smul_ne_zero hb (hn 2),?_⟩
    intro c hc
    apply hs 2 1 (by decide)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a⁻¹ * (c*b),?_⟩
    change c • b • x 2 = a • x 1 at hc
    rw [← smul_smul,← smul_smul,hc,inv_smul_smul₀ ha]
  obtain ⟨v,hv⟩ := exists_linearIndependent_snoc_of_lt_finrank hf
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin];decide)
  obtain ⟨Q,hq⟩ := units_of_basis (Fin.snoc f v) hv
  have hz (i : Fin 2) : (↑Q⁻¹ : Mat K) *ᵥ f i = Pi.single i.castSucc 1 := by
    have hi : (Q : Mat K) *ᵥ Pi.single i.castSucc 1 = f i := by
      rw [hq,Fin.snoc_castSucc]
    rw [← hi,Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  refine ⟨Q⁻¹,a,b,hz 0,hz 1,?_⟩
  rw [he,Matrix.mulVec_add]
  exact congrArg₂ (· + ·) (hz 0) (hz 1)

end R21
