import R21.NCoeff
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

theorem restricted_zero (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (a y h f : ProfileCol K) (hya : y ⬝ᵥ a ≠ 0)
    (b : PhysicalAtom d) (hb : a ⬝ᵥ b.first = 0)
    (hli : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (he : η ⬝ᵥ h = 0) (he' : η ⬝ᵥ f = 0) (hi : LinearIndependent K ![h,f])
    (j : Fin 21) (hj : j ∈ axisSet d η y) (c : axisSet d η y → K)
    (hh : ∀ t, ∑ i : axisSet d η y, c i * (h ⬝ᵥ (d.V i.val *ᵥ t)) = 0)
    (hh' : ∀ t, ∑ i : axisSet d η y, c i * (f ⬝ᵥ (d.V i.val *ᵥ t)) = 0) : c = 0 := by
  let P := axisSet d η y
  let z := fun i => if hl : i ∈ P then c ⟨i,hl⟩ else 0
  have hz (i) (hi : i ∉ P) : z i = 0 := dif_neg hi
  have test (u : ProfileCol K) (hu : ∀ t, ∑ i : P, c i * (u ⬝ᵥ (d.V i.val *ᵥ t)) = 0) (T : Mat K) :
      (∑ i, z i • d.toCoefficients.physicalContraction η i T) ⬝ᵥ u = 0 := by
    let g := fun i => z i * (u ⬝ᵥ (d.V i *ᵥ (T *ᵥ (d.U i *ᵥ η))))
    rw [dotProduct_comm,dotProduct_sum]
    simp only [dotProduct_smul,smul_eq_mul,Coefficients.physicalContraction_apply]
    change ∑ i, g i = 0
    have hsub : ∑ i, g i = ∑ i : P, g i.val := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ P)) (by intro i;simp) g]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have h : i ∉ P := fun hp => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
      unfold g
      rw [hz i h,zero_mul]
    rw [hsub]
    refine Eq.trans ?_ (hu (T *ᵥ (d.U j *ᵥ η)))
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    rw [same_col hn core hf y _ j i.property hj,show z i.val = c i from dif_pos i.property]
  have hem : z ∈ d.toCoefficients.gamma.range := by
    apply coeff_in_gamma hn hli
    intro T
    obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η h f _ hn he he' hi (test h hh T) (test f hh' T)
    exact Submodule.mem_span_singleton.mpr ⟨r,hr.symm⟩
  have hez := no_axis_word hn core hf ht a y hya b hb z (fun i h => by
    by_contra hn';exact h (hz i hn')) hem
  funext i
  exact (show c i = z i.val from by unfold z;rw [dif_pos i.property]).trans (congrFun hez i.val)

#print axioms restricted_zero
end R21.Terminal
