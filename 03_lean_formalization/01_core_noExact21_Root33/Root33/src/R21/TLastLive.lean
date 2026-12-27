import R21.TRotateOpen
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem last_live (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η)
    (e : PhysicalAtom d.rotate.rotate) (a : ProfileCol K) (ha : a ≠ 0)
    {k t : Fin 21} (hk : k ∈ e.support)
    (hak : a ⬝ᵥ (d.U k *ᵥ η) = 0) (hat : a ⬝ᵥ (d.U t *ᵥ η) = 0) :
    ∃ r ∈ e.support, r ≠ k ∧ r ≠ t ∧ a ⬝ᵥ (d.U r *ᵥ η) ≠ 0 := by
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨v,hv⟩ := d.exists_normalizing_row η hn h1
  have hh : e.last ⬝ᵥ η ≠ 0 := by
    obtain ⟨m,_,hm⟩ := next_row (d := d.rotate) e k hk
    change d.U k = vecMulVec m e.last at hm
    intro h0
    have h' := hv k
    rw [hm,vecMulVec_mulVec,op_smul_eq_smul,h0,zero_smul,dotProduct_zero] at h'
    exact zero_ne_one h'
  by_contra! hall
  have hz : e.test * vecMulVec η a = 0 := by
    rw [d.exact_formula]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r ∈ e.support
    · have h0 : a ⬝ᵥ (d.U r *ᵥ η) = 0 := by
        by_cases h : r = k
        · exact h.symm ▸ hak
        by_cases h' : r = t
        · exact h'.symm ▸ hat
        exact hall r hr h h'
      rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,h0,zero_mul,zero_smul]
    have h0 : trace (d.V r * e.test) = 0 := not_ne_iff.mp hr
    rw [h0,mul_zero,zero_smul]
  rw [PhysicalAtom.test,vecMulVec_mul_vecMulVec] at hz
  exact ((outerProduct_eq_zero_iff _ _).mp hz).elim e.first_ne_zero (smul_ne_zero hh ha)

theorem last_nonzero (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hp : PairEq d η J a y h f ζ) (r : Fin 21)
    (hr : a ⬝ᵥ (d.U r *ᵥ η) ≠ 0) (θ : ProfileCol K)
    (hθ : h ⬝ᵥ (d.V r *ᵥ θ) ≠ 0) :
    d.V r *ᵥ (J.val *ᵥ a) ≠ 0 := by
  intro hx
  have ha := hp.2.2.2 r a
  rw [hx,dotProduct_zero,dotProduct_zero,mul_zero,add_zero] at ha
  have h0 := (mul_eq_zero.mp ha.symm).resolve_left hr
  have hh := hp.2.2.2 r ((↑(J⁻¹) : Mat K) *ᵥ θ)
  rw [show J.val *ᵥ ((↑(J⁻¹) : Mat K) *ᵥ θ) = θ by rw [mulVec_mulVec,Units.mul_inv,one_mulVec],
    hx,dotProduct_zero,mul_zero,add_zero,h0,mul_zero] at hh
  exact hθ hh

#print axioms last_live
#print axioms last_nonzero
end R21.Pole
