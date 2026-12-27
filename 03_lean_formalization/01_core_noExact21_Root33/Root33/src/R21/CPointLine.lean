import R21.CThreePoints

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {D : Submodule K (Mat K)}
  {x y : Fin 3 → Fin 3 → K}

theorem perp_line (a b w : Fin 3 → K) (ha : a ≠ 0) (hb : b ∉ K ∙ a)
    (hw : w ≠ 0) (hw1 : a ⬝ᵥ w = 0) (hw2 : b ⬝ᵥ w = 0)
    (z : Fin 3 → K) (hz1 : a ⬝ᵥ z = 0) (hz2 : b ⬝ᵥ z = 0) : z ∈ K ∙ w := by
  let F := (K ∙ a) ⊔ (K ∙ b)
  have hdim : 2 ≤ finrank K F := by
    have hlt : (K ∙ a) < F := lt_of_le_of_ne le_sup_left (by
      intro he
      have hi : (K ∙ b) ≤ F := le_sup_right
      exact hb (he.symm ▸ hi (Submodule.mem_span_singleton_self b)))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton ha] at this
    omega
  have hm (v : Fin 3 → K) (h1 : a ⬝ᵥ v = 0) (h2 : b ⬝ᵥ v = 0) :
      v ∈ coordinateOrthogonal F := by
    change F ≤ ((dotProductBilin K K).flip v).ker
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h2)
  have he : (K ∙ w) ≤ coordinateOrthogonal F :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (hm w hw1 hw2)
  have hh := Submodule.finrank_mono he
  have heq : (K ∙ w) = coordinateOrthogonal F := by
    apply Submodule.eq_of_le_of_finrank_eq he
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,finrank_span_singleton hw] at hh ⊢
    omega
  rw [heq]
  exact hm z hz1 hz2

theorem PolarTriple.line_image (h : PolarTriple D x y) (hx : LinearIndependent K x)
    (w : Fin 3 → K) (hw : w ≠ 0) (hz : ∀ i, y i ⬝ᵥ w = 0) (i : Fin 3)
    (A : Mat K) (ha : A ∈ touch D (x i) (y i)) :
    A.mulVecLin.range ≤ K ∙ w := by
  obtain ⟨hd,h0,h1⟩ := (touch_iff _ _ _).mp ha
  have hs : Submodule.span K (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hx,Module.finrank_fintype_fun_eq_card])
  have he : Submodule.span K (Set.range x) ≤ (K ∙ w).comap A.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change A *ᵥ x j ∈ K ∙ w
    by_cases hij : i = j
    · subst j
      rw [h0]
      exact Submodule.zero_mem _
    apply perp_line (y i) (y j) w (h.1 i).2.1 (h.2.2.1 i j hij) hw (hz i) (hz j)
    · rw [dotProduct_mulVec,h1,zero_dotProduct]
    · exact (h.1 j).2.2 _ hd
  rw [hs] at he
  rintro _ ⟨v,rfl⟩
  exact he Submodule.mem_top

theorem PolarTriple.line_in (h : PolarTriple D x y) (hx : LinearIndependent K x)
    (w : Fin 3 → K) (hw : w ≠ 0) (hz : ∀ i, y i ⬝ᵥ w = 0) (i : Fin 3) :
    coordinateHyperplane (x i) ≤ D.comap (vecMulVecBilin K K w) := by
  let f : (Fin 3 → K) →ₗ[K] Mat K := vecMulVecBilin K K w
  let F := coordinateHyperplane (x i)
  let H := touch D (x i) (y i)
  have ht : H ≤ F.map f := by
    intro A ha
    have hcol := h.line_image hx w hw hz i A ha
    have hh : A ∈ fixedColumnSpace (Q := Fin 3) w := by
      rw [← transpose_mem_matricesInto_span_iff,mem_matricesInto]
      rw [← Matrix.mulVecLin_transpose, Matrix.transpose_transpose]
      exact hcol
    obtain ⟨q,he⟩ := hh
    refine ⟨q,?_,he⟩
    have h0 := ((touch_iff _ _ _).mp ha).2.1
    change vecMulVec w q = A at he
    rw [← he,vecMulVec_mulVec,op_smul_eq_smul] at h0
    change x i ⬝ᵥ q = 0
    rw [dotProduct_comm]
    exact (smul_eq_zero.mp h0).resolve_right hw
  have hd : finrank K F + 1 = 3 := finrank_coordinateHyperplane_add_one _ (h.1 i).1
  have hb : 2 ≤ finrank K H := h.2.2.2 i
  have hu := Submodule.finrank_mono ht
  have hl := Submodule.finrank_map_le f F
  have heq := Submodule.eq_of_le_of_finrank_eq ht (by omega)
  intro q hq
  have hm : f q ∈ H := heq.symm ▸ (show f q ∈ F.map f from Submodule.mem_map_of_mem hq)
  exact ((touch_iff _ _ _).mp hm).1

end R21
