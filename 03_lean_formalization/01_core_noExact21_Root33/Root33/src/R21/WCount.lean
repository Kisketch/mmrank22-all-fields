import R21.ActualFirstRankSum
import R21.WStrict
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

def G (d : Full K) (η : Col K) : Set (Fin 21) := {i | Active (D d η) i}

theorem Five.lower (h : Five d η) : 15 ≤ (G d η).ncard := by
  let E := conductorPhysicalSpace d.toCoefficients.gamma (M d η)
  let T := d.toCoefficients.physicalContractionSpan η (G d η)
  let b := (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 3)).domRestrict E
  have hin : Function.Injective b := fun _ _ he => Subtype.ext (matrixTracePairing_injective he)
  have hs (v : E) (x : Col K) : separableMap b x v ∈ T :=
    d.conductorPhysicalSpace_separable_mem η h.good.1 (G d η)
      (fun w hw i hi => ⟨w,hw,hi⟩) v.val v.property x
  have ht := finrank_le_of_separable_maps_and_line b hin ⊤ T η h.good.1
    (fun v => hs v η) (fun v _ => hs v)
  have he : finrank K E = 5 := (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  rw [finrank_top,he,Fintype.card_fin] at ht
  exact ht.trans (d.toCoefficients.finrank_physicalContractionSpan_le η (G d η))

theorem pure_count (d : Full K) (J : Set (Fin 21))
    (hp : ∀ i ∈ J, (d.U i).rank ≤ 1) : J.ncard ≤ 17 := by
  classical
  by_contra! hlarge
  let c (i : Fin 21) := if i ∈ J then 1 else 3
  have hu (i : Fin 21) : (d.U i).rank ≤ c i := by
    unfold c
    split
    · exact hp i ‹_›
    · exact (d.U i).rank_le_card_height
  have hsum : ∑ i, c i = J.ncard + 3 * Jᶜ.ncard := by
    have e (i : Fin 21) : c i = (if i ∈ J then 1 else 0) + (if i ∈ Jᶜ then 3 else 0) := by
      by_cases h : i ∈ J <;> simp [c,h]
    simp_rw [e]
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
      Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one]
    rw [Set.ncard_eq_toFinset_card,Set.ncard_eq_toFinset_card,mul_comm 3]
    simp [Set.toFinset]
  have hl : 27 ≤ ∑ i, (d.U i).rank := MMRank.actual_rank_sum_lower d
  have hc := J.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hc
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  have ht : (∑ i, (d.U i).rank) ≤ 27 := by omega
  have he (i : Fin 21) : (d.U i).rank = c i := by
    by_contra hn
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hu i)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hu i) hn⟩
    omega
  have hs : Jᶜ.ncard ≤ 1 := by
    apply (Set.ncard_le_one (Set.toFinite _)).mpr
    intro i hi j hj
    by_contra hij
    exact not_tight ht i j (by rw [he];exact if_neg hi) (by rw [he];exact if_neg hj) hij
  omega

theorem Five.window (h : Five d η) (hg : MatrixDirectionGeneric d.U η)
    (hr : Regular (M d η) (D d η)) :
    15 ≤ (G d η).ncard ∧ (G d η).ncard ≤ 17 := by
  refine ⟨h.lower,pure_count d _ ?_⟩
  intro i hi
  obtain ⟨r,hv⟩ := h.pure hg hr i hi
  rw [← hv]
  exact Matrix.rank_vecMulVec_le _ _

end R21.W
