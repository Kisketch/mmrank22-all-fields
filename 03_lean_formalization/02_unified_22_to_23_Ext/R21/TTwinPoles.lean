import R21.TAxialPair
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Samples
variable {b : Family d} (S : Samples b)

variable [Infinite K] {D : Form K}

theorem no_two_blind {E : Form K} (hD : S.IsPole D) (hE : S.IsPole E) (hne : D ≠ E)
    (hd : D (d.V b.r *ᵥ b.x) = 0) (he : E (d.V b.r *ᵥ b.x) = 0) : False := by
  obtain ⟨i,hi,hs,c,hc,hv⟩ := S.parallel_label hD hE hne hd he
  obtain ⟨hn,hz⟩ := S.axial_pair i hi c hc hv
  apply crossProduct_ne_zero_iff_linearIndependent.mpr _ hz
  rw [linearIndependent_fin2]
  refine ⟨fun h => b.hσ (by rw [show d.V b.r *ᵥ b.T = 0 from h,dotProduct_zero]),?_⟩
  intro u hu
  change u • (d.V b.r *ᵥ b.T) = d.V i *ᵥ b.T at hu
  rw [← hu,dotProduct_smul,smul_eq_mul] at hs
  rw [(mul_eq_zero.mp hs).resolve_right b.hσ,zero_smul] at hu
  exact hn hu.symm

theorem two_classes :
    ∃ Q L : Form K, S.IsPole Q ∧ S.IsPole L ∧ Q ≠ L ∧
      Q (d.V b.r *ᵥ b.x) = 0 ∧ L (d.V b.r *ᵥ b.x) ≠ 0 ∧
      b.row b.r = 0 ∧ ∀ D, S.IsPole D → D = Q ∨ D = L := by
  obtain ⟨D,E,hD,hE,hne⟩ := S.two_poles
  obtain ⟨Q,L,hQ,hL,hql,hq,hl⟩ : ∃ Q L, S.IsPole Q ∧ S.IsPole L ∧ Q ≠ L ∧
      Q (d.V b.r *ᵥ b.x) = 0 ∧ L (d.V b.r *ᵥ b.x) ≠ 0 := by
    by_cases hd : D (d.V b.r *ᵥ b.x) = 0
    · exact ⟨D,E,hD,hE,hne,hd,S.no_two_blind hD hE hne hd⟩
    refine ⟨E,D,hE,hD,hne.symm,?_,hd⟩
    by_contra he
    exact hne (S.one_detects hD hE hd he)
  refine ⟨Q,L,hQ,hL,hql,hq,hl,S.rank_one_inactive hL hl,?_⟩
  intro A hA
  by_cases ha : A (d.V b.r *ᵥ b.x) = 0
  · exact Or.inl (by by_contra hn;exact S.no_two_blind hA hQ hn ha hq)
  exact Or.inr (S.one_detects hA hL ha hl)

#print axioms no_two_blind
#print axioms two_classes
end Samples
end R21.Pole
