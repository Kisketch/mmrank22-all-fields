import R21.HRelations
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
theorem add_open {P : ProfileCol K → Prop} (h : R21.Joint.Dense P)
    {Q : ProfileCol K → Prop}
    (hQ : ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ t, OpenAt q t → Q t) :
    R21.Joint.Dense (fun t => P t ∧ Q t) := by
  obtain ⟨q,hq,hQ⟩ := hQ
  intro p hp
  obtain ⟨t,ht,hP⟩ := h _ (mul_ne_zero hp hq)
  unfold OpenAt at ht
  rw [map_mul] at ht
  exact ⟨t,left_ne_zero_of_mul ht,hP,hQ t (right_ne_zero_of_mul ht)⟩

theorem add_test {P : ProfileCol K → Prop} (h : R21.Joint.Dense P) (u : ProfileCol K) :
    R21.Joint.Dense (fun t => P t ∧ (u ≠ 0 → u ⬝ᵥ t ≠ 0)) := by
  by_cases hu : u = 0
  · simpa only [hu,ne_eq,not_true_eq_false,false_implies,and_true] using h
  have hne : dotProductBilin K K u ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one u hu
    intro he
    have hh := DFunLike.congr_fun he v
    change u ⬝ᵥ v = 0 at hh
    rw [dotProduct_comm,hv] at hh
    exact one_ne_zero hh
  intro q hq
  obtain ⟨t,ht,hP,hh⟩ := dense_avoid h _ hne q hq
  exact ⟨t,ht,hP,fun _ => hh⟩

theorem add_avoid {P : ProfileCol K → Prop} (h : R21.Joint.Dense P)
    (M : Mat K) (x : ProfileCol K) (hx : x ≠ 0) :
    R21.Joint.Dense (fun t => P t ∧ (M *ᵥ x = 0 → Avoids t M)) := by
  by_cases hz : M *ᵥ x = 0
  · intro q hq
    obtain ⟨t,ht,hP,hh⟩ := add_open h (matrix_avoid M x hx hz) q hq
    exact ⟨t,ht,hP,fun _ => hh⟩
  simpa only [hz,false_implies,and_true] using h

namespace Axes
variable (A : Axes d c e ξ i)

def Safe (η : ProfileCol K) : Prop :=
  let X := d.V A.r *ᵥ A.x
  let Y := d.V A.t *ᵥ A.x
  let U := d.V A.r *ᵥ e.first
  let V := d.V A.t *ᵥ e.first
  (X = 0 → Avoids η (d.V A.r)) ∧ (Y = 0 → Avoids η (d.V A.t)) ∧
  ((U ⨯₃ V) ≠ 0 → (U ⨯₃ V) ⬝ᵥ η ≠ 0) ∧
  ((X ⨯₃ Y) ≠ 0 → (X ⨯₃ Y) ⬝ᵥ η ≠ 0)

theorem safe_dense {P : ProfileCol K → Prop} (hd : R21.Joint.Dense P) :
    R21.Joint.Dense (fun t => P t ∧ A.Safe t) := by
  have hr := add_avoid hd (d.V A.r) A.x A.hx
  have ht := add_avoid hr (d.V A.t) A.x A.hx
  have h1 := add_test ht ((d.V A.r *ᵥ e.first) ⨯₃ (d.V A.t *ᵥ e.first))
  have h2 := add_test h1 ((d.V A.r *ᵥ A.x) ⨯₃ (d.V A.t *ᵥ A.x))
  intro q hq
  obtain ⟨t,hq',⟨⟨⟨hp,hx⟩,hy⟩,hu⟩,hv⟩ := h2 q hq
  exact ⟨t,hq',hp,hx,hy,hu,hv⟩

theorem one_survives [IsAlgClosed K] (H : Data d c e ξ i η)
    (hg : A.Good η) (hs : A.Safe η) (E : Relations A H) :
    (d.V A.r *ᵥ A.x ≠ 0 ∨ d.V A.t *ᵥ A.x ≠ 0) ∧
    ¬ LinearIndependent K ![d.V A.r *ᵥ A.x,d.V A.t *ᵥ A.x] := by
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  obtain ⟨B,hb0,hb1,hb2⟩ := H.basis_S A.hk A.he A.hj A.hjk A.hji (hg.2.2.1 A.j A.hj)
  constructor
  · by_contra! hh
    have hx1 : d.V A.r *ᵥ H.inputAxis = 0 := by rw [hx,mulVec_smul,hh.1,smul_zero]
    have hx2 : d.V A.t *ᵥ H.inputAxis = 0 := by rw [hx,mulVec_smul,hh.2,smul_zero]
    exact H.not_both B hb0 hb1 hb2 A.r A.t A.hli (H.a_active A.hr A.n A.hn hg.2.2.2.1)
      (H.a_active A.ht A.m A.hm hg.2.2.2.2) hx1 hx2 (H.kill_zero E.hsr hx1 (hs.1 hh.1))
      (H.kill_zero E.hst hx2 (hs.2.1 hh.2)) hs.2.2.1
  intro hli
  have hr := E.hrr
  have ht := E.hrt
  rw [hx,mulVec_smul,dotProduct_smul,smul_eq_mul] at hr ht
  exact quotient_independent _ _ η (hs.2.2.2 (crossProduct_ne_zero_iff_linearIndependent.mpr hli))
    E.R (E.hi.ne_zero 1) E.hR ((mul_eq_zero.mp hr).resolve_left hq) ((mul_eq_zero.mp ht).resolve_left hq)

#print axioms safe_dense
#print axioms one_survives
end Axes
end R21.Solo
