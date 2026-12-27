import R21.WCubic
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {J : Type*} [Fintype J] {B H : Submodule K (J → K)}

namespace Pencil
variable (p : Pencil B H)

theorem rep₂ (hd : finrank K H = 2) (m : J → K) (h : m ∈ H) :
    ∃ a b : K, a • p.b + b • p.c = m := by
  let v : Fin 2 → J → K := ![p.b,p.c]
  have hl : Submodule.span K (Set.range v) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact p.hb
    · exact p.hc
  have he := Submodule.eq_of_le_of_finrank_eq hl (by rw [finrank_span_eq_card p.basis₂,hd];rfl)
  rw [← he,← Fintype.range_linearCombination] at h
  obtain ⟨a,rfl⟩ := h
  exact ⟨a 0,a 1,by simp [v,Fintype.linearCombination_apply,Fin.sum_univ_succ]⟩

theorem rep₄ (hm : finrank K B = 3) (hd : finrank K H = 2) (m : J → K) (h : m ∈ B * H) :
    ∃ a b c d : K, a • p.moment 0 + b • p.moment 1 + c • p.moment 2 + d • p.moment 3 = m := by
  refine Submodule.mul_induction_on h ?_ ?_
  · intro u hu v hv
    obtain ⟨a,b,c,rfl⟩ := p.rep hm u hu
    obtain ⟨e,f,rfl⟩ := p.rep₂ hd v hv
    refine ⟨a*f,b*f+a*e,c*f+b*e,c*e,?_⟩
    funext j
    by_cases hj : Active H j
    · obtain ⟨hb,hy,hz⟩ := p.values j hj
      simp only [moment,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,hb,hy,hz]
      ring
    · have hc : p.c j = 0 := by by_contra e;exact hj ⟨p.c,p.hc,e⟩
      have hb : p.b j = 0 := by by_contra e;exact hj ⟨p.b,p.hb,e⟩
      simp [moment,hc,hb]
  · rintro u v ⟨a,b,c,d,rfl⟩ ⟨e,f,g,k,rfl⟩
    exact ⟨a+e,b+f,c+g,d+k,by simp only [add_smul];abel⟩

theorem span₄ (hm : finrank K B = 3) (hd : finrank K H = 2) :
    Submodule.span K (Set.range (fun n : Fin 4 => p.moment n.val)) = B * H := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact p.cubic _ (by omega)
  · intro m h
    rw [← Fintype.range_linearCombination]
    obtain ⟨a,b,c,d,rfl⟩ := p.rep₄ hm hd m h
    refine ⟨![a,b,c,d],?_⟩
    simp [Fintype.linearCombination_apply,Fin.sum_univ_succ,add_assoc]

theorem basis₄ (hm : finrank K B = 3) (hd : finrank K H = 2) (he : finrank K (B * H) = 4) :
    LinearIndependent K (fun n : Fin 4 => p.moment n.val) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin 4) = finrank K (Submodule.span K (Set.range (fun n : Fin 4 => p.moment n.val)))
  rw [p.span₄ hm hd,he]
  rfl

end Pencil

theorem exact_cut (h1 : (1 : J → K) ∈ B) (he : finrank K (B * H) = 5)
    (i : J) (hi : Active H i) (hr : Regular B (cut H i)) (p : Pencil B (cut H i)) :
    B * cut H i = cut (B * H) i := by
  have hl : B * cut H i ≤ cut (B * H) i := by
    apply Submodule.mul_le.mpr
    intro m hm b hb
    have hz : b i = 0 := hb.2
    exact ⟨Submodule.mul_mem_mul hm hb.1,show m i * b i = 0 by rw [hz,mul_zero]⟩
  have h4 := Pencil.dim_product h1 hr (cut_product h1 i hi he) p
  obtain ⟨b,hb,hbi⟩ := hi
  have hh := cut_dim (H := B * H) i ⟨b,by simpa using Submodule.mul_mem_mul h1 hb,hbi⟩
  exact Submodule.eq_of_le_of_finrank_eq hl (by omega)

end R21.W
