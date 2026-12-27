import R21.TLastLive
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem pinned_input (c : PhysicalAtom d.rotate) (i : Fin 21) (hi : i ∈ c.support)
    (x : ProfileCol K) (hW : d.W i = vecMulVec x c.last)
    (u : Fin 21 → Kˣ) (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (hs : StableInput d η u J a y h f) (h0 : h ⬝ᵥ c.first = 0)
    (hvi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0) :
    ∃ q : K, q ≠ 0 ∧ x = q • (J.val *ᵥ a) ∧
      ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hall⟩ := hs
  obtain ⟨r,_,_,_,_,⟨q,hq,he⟩,hu⟩ := hall c h0
  have hir := hu i hi hvi
  subst r
  obtain ⟨p,hp⟩ := exists_dotProduct_eq_one _ c.last_ne_zero
  have hh := congrArg (fun M : Mat K => M *ᵥ p) (hW.symm.trans he)
  rw [vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
    dotProduct_comm c.last,hp,one_smul,one_smul] at hh
  refine ⟨q,hq,hh,?_⟩
  intro j hj hji
  by_contra hv
  exact hji (hu j hj hv)

theorem off_label (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (b : PhysicalAtom d)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (ha : a ≠ 0) (hap : a ⬝ᵥ b.first = 0)
    (hp : PairEq d η J a y h f ζ)
    (θ : ProfileCol K) (hθ : ∀ i ∉ c.support, h ⬝ᵥ (d.V i *ᵥ θ) ≠ 0)
    {k t : Fin 21} (hc : k ∈ c.support) (he : k ∈ e.support)
    (hat : a ⬝ᵥ (d.U t *ᵥ η) = 0) :
    ∃ r ∈ e.support, r ≠ k ∧ r ≠ t ∧ a ⬝ᵥ (d.U r *ᵥ η) ≠ 0 ∧
      d.V r *ᵥ (J.val *ᵥ a) ≠ 0 := by
  obtain ⟨p,hp'⟩ := b.U_mem (common b c e hc he)
  change vecMulVec b.first p = d.U k at hp'
  have hak : a ⬝ᵥ (d.U k *ᵥ η) = 0 := by
    rw [← hp',vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hap,smul_zero]
  obtain ⟨r,hr,hrk,hrt,har⟩ := last_live hn core hf e a ha he hak hat
  have hor : r ∉ c.support := fun hr' => hrk (adjacent_unique c e ⟨hr',hr⟩ ⟨hc,he⟩)
  exact ⟨r,hr,hrk,hrt,har,last_nonzero J a y h f ζ hp r har θ (hθ r hor)⟩

#print axioms pinned_input
#print axioms off_label
end R21.Pole
