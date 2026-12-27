import R21.ActualFourNonstationary
import MMRank.QuotientMatrixChart
set_option autoImplicit false


namespace MMRank
open Matrix Module
variable {K : Type*} [Field K]

/-- An actual nonzero vector admits a two-dimensional quotient chart and
    right inverse; no chart existence is assumed in the conclusion. -/
theorem actual_three_to_two_quotient_chart (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ (R : Matrix (Fin 2) (Fin 3) K) (F : Matrix (Fin 3) (Fin 2) K),
      R * F = 1 ∧ R *ᵥ x = 0 := by
  classical
  let S : Submodule K (Fin 3 → K) := Submodule.span K {x}
  have hd : finrank K ((Fin 3 → K) ⧸ S) = 2 := by
    rw [Submodule.finrank_quotient, Module.finrank_fintype_fun_eq_card]
    have hs : finrank K S = 1 := finrank_span_singleton hx
    rw [hs]
    norm_num
  have hc : ∃ D : Matrix (Fin 3) (Fin 2) K, ∃ C : Matrix (Fin 2) (Fin 3) K,
      C * D = 1 ∧ S ≤ D.vecMulLinear.ker := by
    have hh := exists_quotient_matrix_chart S
    rw [hd] at hh
    exact hh
  obtain ⟨D,C,hCD,hker⟩ := hc
  refine ⟨D.transpose,C.transpose,?_,?_⟩
  · rw [← Matrix.transpose_mul, hCD, Matrix.transpose_one]
  · have hxs : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
    have hzero := hker hxs
    change x ᵥ* D = 0 at hzero
    simpa [Matrix.mulVec_transpose] using hzero

end MMRank

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K : Type*} [Field K]

/-- A real 21-term four-output-line configuration is impossible under the
    explicit ordinary-direction and physical factor hypotheses. Both quotient
    charts and the physical test input are constructed automatically. -/
theorem exact21_four_physical_line_atoms_impossible
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21))
    (a b s : Fin 3 → K) (G N O : Finset (Fin 21))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hGcard : G.card = 3) (hNcard : N.card = 4) (hGN : Disjoint G N)
    (hGfirst : ∀ i ∈ G, ∃ y : Fin 3 → K, alg.U i = vecMulVec a y)
    (hGsecond : ∀ i ∈ G, ∃ x : Fin 3 → K, alg.V i = vecMulVec x s)
    (hNthird : ∀ i ∈ N, ∃ y : Fin 3 → K, alg.W i = vecMulVec b y)
    (hrest : ∀ i ∉ G ∪ N, ∃ x y z : Fin 3 → K,
      alg.U i = vecMulVec x y + vecMulVec a z)
    (hOsub : O ⊆ (Finset.univ \ (G ∪ N)))
    (hOcard : 8 ≤ O.card) (hOnonzero : ∀ i ∈ O, alg.V i *ᵥ b ≠ 0)
    (hOline : ∀ j ∈ O,
      (O.filter (fun k => ∃ c : K, alg.V k *ᵥ b = c • (alg.V j *ᵥ b))).card ≤ 3) : False := by
  classical
  obtain ⟨R,F,hRF,hRa⟩ := actual_three_to_two_quotient_chart a ha
  obtain ⟨D,E,hDE,hDb⟩ := actual_three_to_two_quotient_chart b hb
  have hGfirst' : ∀ i ∈ G, R * alg.U i = 0 := by
    intro i hi
    obtain ⟨y,hy⟩ := hGfirst i hi
    simp [hy, Matrix.mul_vecMulVec, hRa]
  have hNout : ∀ i ∈ N, D * alg.W i = 0 := by
    intro i hi
    obtain ⟨y,hy⟩ := hNthird i hi
    simp [hy, Matrix.mul_vecMulVec, hDb]
  have hrank : ∀ i ∉ G ∪ N, (R * alg.U i).rank ≤ 1 := by
    intro i hi
    obtain ⟨x,y,z,hu⟩ := hrest i hi
    rw [hu, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hRa]
    simp only [zero_vecMulVec, add_zero]
    exact rank_vecMulVec_le _ _
  exact alg.exact21_four_nonstationary_common_row_impossible R F D E a b s G N O
    hRF hDE hDb hRa ha hGcard hNcard hGN hGfirst' hGsecond hNout hrank
    hOsub hOcard hOnonzero hOline

end MMRank.ExactAlgorithm
