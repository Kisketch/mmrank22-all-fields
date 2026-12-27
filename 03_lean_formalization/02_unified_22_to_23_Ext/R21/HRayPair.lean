import R21.HNoDup
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}


theorem Match.parallel {x z w : ProfileCol K} (hh : Match d x z w η) (hn : η ≠ 0)
    (j k : Fin 21) (q : K) (hx : d.V j *ᵥ x = q • (d.V k *ᵥ x))
    (hj : d.V j *ᵥ x ≠ 0) (hk : d.V k *ᵥ x ≠ 0)
    (hm : w ⬝ᵥ (d.U j *ᵥ η) ≠ 0) (hm' : w ⬝ᵥ (d.U k *ᵥ η) ≠ 0)
    (ht : η ∉ Submodule.span K {d.V j *ᵥ z,d.V k *ᵥ z}) :
    ∃ r : K, d.V j *ᵥ z = r • (d.V k *ᵥ z) := by
  obtain ⟨P,Q,R,S,_,hi,_,_,hr,hs,he⟩ := hh
  obtain ⟨a,_,ha,ha'⟩ := he j hj hm
  obtain ⟨b,hb,hb',hb''⟩ := he k hk hm'
  let l := a*q/b
  have h0 (u v : ProfileCol K) (hu : u ⬝ᵥ (d.V j *ᵥ z) = a * (v ⬝ᵥ (d.V j *ᵥ x)))
      (hv : u ⬝ᵥ (d.V k *ᵥ z) = b * (v ⬝ᵥ (d.V k *ᵥ x))) :
      (d.V j *ᵥ z - l • (d.V k *ᵥ z)) ⬝ᵥ u = 0 := by
    rw [dotProduct_comm,dotProduct_sub,hu,hx,dotProduct_smul,dotProduct_smul,hv,smul_eq_mul,smul_eq_mul]
    unfold l
    field_simp
    <;> ring
  obtain ⟨r,hh⟩ := two_q_annihilators_detect_line η R S _ hn hr hs hi (h0 _ _ ha hb') (h0 _ _ ha' hb'')
  by_cases h : r = 0
  · rw [h,zero_smul] at hh
    exact ⟨l,sub_eq_zero.mp hh⟩
  apply (ht _).elim
  have hm0 : d.V j *ᵥ z - l • (d.V k *ᵥ z) ∈ Submodule.span K {d.V j *ᵥ z,d.V k *ᵥ z} :=
    Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [hh] at hm0
  simpa only [inv_smul_smul₀ h] using Submodule.smul_mem _ r⁻¹ hm0

theorem pair_avoid (u v : ProfileCol K) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ t, OpenAt q t → t ∉ Submodule.span K {u,v} := by
  apply perp_open
  intro h
  have hs := finrank_span_le_card (R := K) ({u,v} : Set (ProfileCol K))
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hs
  have hh := hs.trans (Set.ncard_insert_le u {v})
  rw [h,finrank_top] at hh
  simp [ProfileCol] at hh

#print axioms Match.parallel
#print axioms pair_avoid
end Axes
end R21.Solo
