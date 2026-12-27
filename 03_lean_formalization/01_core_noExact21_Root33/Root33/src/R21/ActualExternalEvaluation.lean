import R21.ActualTwoAxisFullRead
set_option autoImplicit false

namespace MMRank
open Matrix Module MMRank.ExactAlgorithm
open scoped Classical BigOperators
variable {K : Type*} [Field K]

theorem two_independent_q_annihilators_span
    (q f g : Fin 3 → K) (hq : q ≠ 0) (hf : q ⬝ᵥ f = 0)
    (hg : q ⬝ᵥ g = 0) (hli : LinearIndependent K ![f,g]) :
    Submodule.span K (Set.range (![f,g] : Fin 2 → (Fin 3 → K))) = twoAxisRowSpace q := by
  classical
  let l := twoAxisDot q
  have hlne : l ≠ 0 := by
    intro hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
    have hh := DFunLike.congr_fun hz (Pi.single i 1)
    have hqi : q i = 0 := by simpa [l,twoAxisDot,dotProduct,Pi.single_apply] using hh
    exact hi hqi
  have hFdim : finrank K (twoAxisRowSpace q) = 2 := by
    have hh := l.finrank_range_add_finrank_ker
    rw [Module.Dual.range_eq_top_of_ne_zero hlne, finrank_top, finrank_self,
      Module.finrank_fintype_fun_eq_card] at hh
    simp only [Fintype.card_fin] at hh
    change finrank K l.ker = 2
    omega
  have hle : Submodule.span K (Set.range (![f,g] : Fin 2 → (Fin 3 → K))) ≤ twoAxisRowSpace q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> assumption
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_eq_card hli, hFdim]
  decide

theorem two_q_annihilators_detect_line
    (q f g x : Fin 3 → K) (hq : q ≠ 0) (hf : q ⬝ᵥ f = 0)
    (hg : q ⬝ᵥ g = 0) (hli : LinearIndependent K ![f,g])
    (hxf : x ⬝ᵥ f = 0) (hxg : x ⬝ᵥ g = 0) : ∃ c : K, x = c • q := by
  classical
  by_contra hx
  have hxq : LinearIndependent K ![x,q] := by
    rw [linearIndependent_fin2]
    refine ⟨hq, ?_⟩
    intro c hc
    exact hx ⟨c,hc.symm⟩
  obtain ⟨r,_,hrx,hrq,_,_⟩ := two_independent_dual_rows x q hxq
  have hrmem : r ∈ twoAxisRowSpace q := by
    change q ⬝ᵥ r = 0
    rwa [dotProduct_comm]
  rw [← two_independent_q_annihilators_span q f g hq hf hg hli] at hrmem
  have hrpair : r ∈ Submodule.span K {f,g} := by
    have heq : Set.range (![f,g] : Fin 2 → (Fin 3 → K)) = {f,g} := by
      ext z
      simp [eq_comm, or_comm]
    rw [heq] at hrmem
    exact hrmem
  obtain ⟨c,d,hr⟩ := Submodule.mem_span_pair.mp hrpair
  have hzero : x ⬝ᵥ r = 0 := by
    rw [← hr, dotProduct_add, dotProduct_smul, dotProduct_smul, hxf, hxg]
    simp
  rw [dotProduct_comm, hrx] at hzero
  exact one_ne_zero hzero

end MMRank
