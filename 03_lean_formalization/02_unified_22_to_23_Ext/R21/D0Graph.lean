import R21.D0Rank
import R21.D0Spectral
import MMRank.RestrictedRankBudget

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators

namespace Kernel21.D0

variable {K I : Type*} [Field K] [Fintype I]

theorem section_bound (s : Set I) :
    finrank K (coordinateSection K (⊤ : Submodule K (I → K)) s) ≤ s.ncard := by
  classical
  let A := coordinateSection K (⊤ : Submodule K (I → K)) s
  let f : A →ₗ[K] (s → K) := LinearMap.pi fun i => (LinearMap.proj i.val).comp A.subtype
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact congrFun h ⟨i, hi⟩
    · rw [(mem_coordinateSection.mp u.property).2 i hi,
        (mem_coordinateSection.mp v.property).2 i hi]
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Set.fintypeCard_eq_ncard] at h
  exact h

namespace Pair
variable {d : Alg K I} (p : Pair d) (e : p.Frame)

def activeY : Set p.J := {i | ∃ v, p.readV p.r v i ≠ 0}

def visible : Submodule K (p.J → K) :=
  coordinateSection K ⊤ p.activeY

theorem visible_output :
    p.visible.map p.synth ⊔ Submodule.span K (d.W '' p.H) = ⊤ := by
  classical
  let A := p.visible.map p.synth ⊔ Submodule.span K (d.W '' p.H)
  obtain ⟨c, hc⟩ := exists_dotProduct_eq_one p.r p.hr
  rw [dotProduct_comm] at hc
  have hout (v u : Vec K) : vecMulVec v u ∈ A := by
    have h := d.exact_formula (vecMulVec c u) (vecMulVec v p.r)
    rw [outer_mul, hc, one_smul, Coefficients.evaluate] at h
    rw [h]
    apply Submodule.sum_mem
    intro i _
    by_cases hh : i ∈ p.H
    · apply Submodule.smul_mem
      exact (show Submodule.span K (d.W '' p.H) ≤ A from le_sup_right)
        (Submodule.subset_span ⟨i, hh, rfl⟩)
    by_cases hf : i ∈ p.F
    · rw [p.vanishF hf v p.r p.orth, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    by_cases hz : trace (d.V i * vecMulVec v p.r) = 0
    · rw [hz, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    let j : p.J := ⟨i, fun h => h.elim hf hh⟩
    have hj : j ∈ p.activeY := ⟨v, hz⟩
    apply Submodule.smul_mem
    apply (show p.visible.map p.synth ≤ A from le_sup_left)
    refine ⟨Pi.single j 1, mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩, ?_⟩
    · intro k hk
      exact Pi.single_eq_of_ne (show k ≠ j from fun h => hk (h.symm ▸ hj)) _
    · change (∑ k : p.J, ((Pi.single j (1 : K) : p.J → K) k) • d.W k.val) = d.W j.val
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, zero_smul]
      · simp
  apply top_unique
  intro M _
  have hm : M = ∑ i, vecMulVec (Pi.single i 1) (M i) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
  rw [hm]
  exact Submodule.sum_mem A (fun i _ => hout _ _)

theorem graph_bound :
    6 ≤ finrank K (p.visible.map p.synth) := by
  classical
  have h := Submodule.finrank_sup_add_finrank_inf_eq (p.visible.map p.synth)
    (Submodule.span K (d.W '' p.H))
  rw [p.visible_output, finrank_top, show finrank K (Mat K) = 9 by
    simp [Mat, Module.finrank_matrix]] at h
  have hb : finrank K (Submodule.span K (d.W '' p.H)) ≤ p.H.ncard :=
    d.rotate.rotate.finrank_span_coefficients_le_ncard _
  rw [show p.H.ncard = 3 from p.right] at hb
  suffices hh : 6 + 3 ≤ finrank K (p.visible.map p.synth) + 3 from Nat.le_of_add_le_add_right hh
  exact le_trans (le_trans (Nat.le_add_right 9 _) h.le) (Nat.add_le_add_left hb _)

noncomputable def relationsY := coordinateSection K p.synth.ker p.activeY

theorem relations_bound (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4) :
    finrank K p.relationsY ≤ 5 := by
  classical
  have hcard := p.activeY.ncard_add_ncard_compl
  rw [holes, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at hcard
  have h := finrank_map_add_le_of_le_ker p.synth p.visible p.relationsY
    (inf_le_inf_right _ le_top) inf_le_left
  have hb : finrank K p.visible ≤ p.activeY.ncard := section_bound p.activeY
  have ht := p.graph_bound
  omega

end Pair
end Kernel21.D0