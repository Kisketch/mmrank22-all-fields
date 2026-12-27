import R21.HReadout
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

variable [IsAlgClosed K]

include V in
theorem no_mixed_label (j : Fin 21) (hj : F.InMix j) : False := by
  let T := A.primary j
  let U := poly F.X * C (F.Y (A.observed j)) * poly (A.primary i)
  let W := C (F.X (A.observed j)) * A.cleared j
  let L := fun v => sideForm A (d.U ξ *ᵥ v)
  have ht0 : T c.first = 0 := by
    by_contra hh
    exact hj.2.2.1 (F.anchor_plane j (prim_at_p _ hh)).2
  have hu : eval c.first U ≠ 0 := by
    unfold U
    rw [map_mul,map_mul,poly_eval,eval_C,poly_eval,Xbase,one_mul]
    exact mul_ne_zero hj.2.2.1 (primary_p (A := A) i A.hi)
  have test (v) (hv : V.P v) :
      ∃ g, Jet.Second V.P c.first g ∧ ∀ t, V.P t →
        eval t U * L v t * T t = g t * eval t W := by
    obtain ⟨g,hg,he⟩ := V.second_readout hv
    refine ⟨g,hg,?_⟩
    intro t ht
    unfold U L T W
    rw [map_mul,map_mul,map_mul,poly_eval,poly_eval,eval_C,eval_C,
      clear_offset _ _ _ (V.valid t ht).2.1]
    linear_combination (F.Y (A.observed j) * A.primary i t * A.primary j t) * he t ht -
      (g t * A.primary i t) * V.mixed_ratio t ht j hj.1
  obtain ⟨θ,_,hθ⟩ := V.dense 1 one_ne_zero
  have hL (v) (hv : V.P v) : L v c.first = 0 := by
    obtain ⟨g,hg,he⟩ := test v hv
    have hh := hg.test_zero V.dense T ht0 (U*poly (L v)) W
      (by intro t ht;rw [map_mul,poly_eval,he t ht]) θ (V.good θ hθ j hj.2.2.2)
    rw [map_mul,poly_eval] at hh
    exact (mul_eq_zero.mp hh).resolve_left hu
  have hkill : A.side c.first ᵥ* d.U ξ = 0 := by
    apply dense_annihilate
    intro q hq
    obtain ⟨t,ht,hp⟩ := V.dense q hq
    exact ⟨t,ht,by dsimp only;rw [← side_eval];exact hL t hp⟩
  have hW : eval c.first W = 0 := by
    have hs : c.last ⬝ᵥ (d.U j *ᵥ c.first) = 0 := ht0
    have hcol : d.U j *ᵥ c.first ∈ (d.U ξ).mulVecLin.range := by rw [A.plane];exact hs
    obtain ⟨t,ht⟩ := hcol
    have h0 : A.side c.first ⬝ᵥ (d.U j *ᵥ c.first) = 0 := by
      rw [← ht]
      change A.side c.first ⬝ᵥ (d.U ξ *ᵥ t) = 0
      rw [dotProduct_mulVec,hkill,zero_dotProduct]
    unfold W
    rw [map_mul,cleared_eval,h0,show A.primary j c.first = 0 from ht0,mul_zero,mul_zero,sub_zero,mul_zero]
  have hline : A.side θ ᵥ* d.U ξ = 0 := by
    apply dense_annihilate
    intro q hq
    obtain ⟨v,hv,hp⟩ := V.dense q hq
    obtain ⟨g,hg,he⟩ := test v hp
    have hh := hg.test_twice V.dense T (L v) ht0 (hL v hp) U W hu hW he θ
      (V.good θ hθ j hj.2.2.2)
    exact ⟨v,hv,by dsimp only;rw [← side_eval];exact hh⟩
  obtain ⟨_,hg,_,H,_⟩ := V.valid θ hθ
  have hmem : d.U A.r *ᵥ θ ∈ (d.U ξ).mulVecLin.range := by
    rw [A.plane];exact Data.high_read A.hk A.he A.hr A.hrk
  obtain ⟨v,hv⟩ := hmem
  apply (A.side_pair H hg).2.2.2.1
  rw [← hv]
  change A.side θ ⬝ᵥ (d.U ξ *ᵥ v) = 0
  rw [dotProduct_mulVec,hline,zero_dotProduct]

end Variation

theorem no_mixed [IsAlgClosed K] (hd : R21.Joint.Dense (F.At p)) : ¬ F.Mixed := by
  intro hm
  obtain ⟨V⟩ := F.system_data hd
  obtain ⟨j,hj⟩ := F.mixed_member hm
  exact V.no_mixed_label j hj

#print axioms Variation.no_mixed_label
#print axioms no_mixed
end Plane
end Axes
end R21.Solo
