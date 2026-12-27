import R21.WPivot
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)}

namespace Pencil

variable (p : Pencil B H)

noncomputable def param (j : J) := p.b j / p.c j

theorem values (j : J) (hj : Active H j) :
    p.b j = p.param j * p.c j ∧ p.y j = p.param j * p.x j ∧
    p.z j = p.param j ^ 2 * p.x j := by
  have hc := p.full j hj
  have hb : p.b j = p.param j * p.c j := (div_mul_cancel₀ _ hc).symm
  have hy : p.y j = p.param j * p.x j := by
    apply mul_right_cancel₀ hc
    rw [← show p.x j * p.b j = p.y j * p.c j from congrFun p.rec₁ j,hb]
    ring
  refine ⟨hb,hy,?_⟩
  apply mul_right_cancel₀ hc
  rw [← show p.y j * p.b j = p.z j * p.c j from congrFun p.rec₂ j,hb,hy]
  ring

theorem rep (hm : finrank K B = 3) (m : J → K) (h : m ∈ B) :
    ∃ a b c : K, a • p.x + b • p.y + c • p.z = m := by
  let v : Fin 3 → J → K := ![p.x,p.y,p.z]
  have hl : Submodule.span K (Set.range v) ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact p.hx
    · exact p.hy
    · exact p.hz
  have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [finrank_span_eq_card p.basis₃,hm];rfl)
  rw [← he,← Fintype.range_linearCombination] at h
  obtain ⟨a,rfl⟩ := h
  exact ⟨a 0,a 1,a 2,by simp [v,Fintype.linearCombination_apply,Fin.sum_univ_succ,add_assoc]⟩

theorem nz (hm : finrank K B = 3) (h1 : (1 : J → K) ∈ B) (j : J) (hj : Active H j) :
    p.x j ≠ 0 := by
  obtain ⟨a,b,c,he⟩ := p.rep hm 1 h1
  obtain ⟨_,hy,hz⟩ := p.values j hj
  intro hx
  have e := congrFun he j
  simp [hy,hz,hx] at e

noncomputable def moment (n : ℕ) : J → K := fun j => p.x j * p.c j * p.param j ^ n

theorem cubic (n : ℕ) (hn : n ≤ 3) : p.moment n ∈ B * H := by
  have he : p.moment n = ![p.x*p.c,p.y*p.c,p.z*p.c,p.z*p.b] (⟨n,by omega⟩ : Fin 4) := by
    funext j
    by_cases hj : Active H j
    · obtain ⟨hb,hy,hz⟩ := p.values j hj
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> simp [moment,hb,hy,hz] <;> ring
    · have hc : p.c j = 0 := by by_contra e;exact hj ⟨p.c,p.hc,e⟩
      have hb : p.b j = 0 := by by_contra e;exact hj ⟨p.b,p.hb,e⟩
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl <;> simp [moment,hb,hc]
  rw [he]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl|rfl
  · exact Submodule.mul_mem_mul p.hx p.hc
  · exact Submodule.mul_mem_mul p.hy p.hc
  · exact Submodule.mul_mem_mul p.hz p.hc
  · exact Submodule.mul_mem_mul p.hz p.hb

theorem dim_product (h1 : (1 : J → K) ∈ B) (hr : Regular B H)
    (he : finrank K (B * H) ≤ 4) (w : Pencil B H) :
    finrank K (B * H) = 4 := by
  have hc0 : w.c ≠ 0 := w.basis₂.ne_zero 1
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc0
  let b := w.b - w.param j • w.c
  have hb : b ∈ H := H.sub_mem w.hb (H.smul_mem _ w.hc)
  have hbj : b j = 0 := by
    change w.b j - w.param j * w.c j = 0
    exact sub_eq_zero.mpr (w.values j ⟨w.c,w.hc,hj⟩).1
  have hbn : b ≠ 0 := by
    intro e
    exact (linearIndependent_fin2.mp w.basis₂).2 (w.param j) (sub_eq_zero.mp e).symm
  have hl : Part B b < B * H := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨m,hm,rfl⟩
      exact Submodule.mul_mem_mul hm hb
    · intro hs
      obtain ⟨m,_,hm⟩ := Submodule.mem_map.mp (hs (Submodule.mul_mem_mul h1 w.hc))
      have h := congrFun hm j
      change m j * b j = 1 * w.c j at h
      rw [hbj,mul_zero,one_mul] at h
      exact hj h.symm
  have ht := Submodule.finrank_lt_finrank_of_lt hl
  rw [hr b hb hbn] at ht
  omega

end Pencil
end R21.W
