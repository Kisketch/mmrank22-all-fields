import R21.HProper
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

theorem proper_pair (u v : ProfileCol K) :
    Submodule.span K {u,v} ≠ ⊤ := by
  intro he
  have hh : finrank K (Submodule.span K (Set.range ![u,v])) ≤ Fintype.card (Fin 2) :=
    finrank_range_le_card (R := K) ![u,v]
  rw [show Set.range ![u,v] = {u,v} by ext t;simp [or_comm],he,finrank_top,Fintype.card_fin,
      show finrank K (ProfileCol K) = 3 by simp [ProfileCol]] at hh
  omega

theorem unrelated {U W B : ProfileCol K} (h : V.Equation U W B) (hb : B ≠ 0)
    (a b : K) (he : ∀ t, V.P t → a * sideSlope A t + b * A.slope t = 0) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · refine ⟨ha,?_⟩
    by_contra hn
    apply hb
    apply V.proper_zero U W B h _ (proper_pair U B)
    intro t ht
    have hh := he t ht
    rw [ha,zero_mul,zero_add] at hh
    rw [(mul_eq_zero.mp hh).resolve_left hn,zero_smul,sub_zero]
    exact Submodule.mem_span_pair.mpr ⟨sideSlope A t, -V.δ t,by simp only [neg_smul,sub_eq_add_neg]⟩
  exfalso
  apply hb
  apply V.proper_zero U W B h _ (proper_pair (b • U + a • W) B)
  intro t ht
  have hh : a * sideSlope A t = -(b * A.slope t) := eq_neg_of_add_eq_zero_left (he t ht)
  let M := Submodule.span K {b • U + a • W,B}
  have hmem : a • (sideSlope A t • U - A.slope t • W - V.δ t • B) ∈ M := by
    apply Submodule.mem_span_pair.mpr
    refine ⟨-A.slope t,-(a*V.δ t),?_⟩
    rw [smul_sub,smul_sub,smul_smul a _ U,hh]
    module
  simpa only [inv_smul_smul₀ ha] using M.smul_mem a⁻¹ hmem

theorem homogeneous {U W B : ProfileCol K} (h : V.Equation U W B) (hb : B ≠ 0)
    {u w : ProfileCol K} (he : V.Equation u w 0) : u = 0 ∧ w = 0 := by
  let M := Submodule.span K {u,w}
  have hd := add_open V.dense (perp_open M (proper_pair u w))
  let V' := V.restrictTo _ hd (fun _ ht => ht.1)
  have h' : V'.Equation U W B := fun t ht => h t ht.1
  have hz (t) (ht : V'.P t) : sideSlope A t • u - A.slope t • w = 0 := by
    have hh := he t ht.1
    rw [smul_zero,sub_zero] at hh
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hh
    by_cases h0 : r = 0
    · rw [h0,zero_smul] at hr
      exact hr.symm
    have hm : r • t ∈ M := by
      rw [hr]
      exact Submodule.mem_span_pair.mpr ⟨sideSlope A t, -A.slope t,by simp only [neg_smul,sub_eq_add_neg]⟩
    apply (ht.2 _).elim
    simpa only [inv_smul_smul₀ h0] using M.smul_mem r⁻¹ hm
  have hcoord (i) := V'.unrelated h' hb (u i) (-(w i)) (by
    intro t ht
    have hh := congrFun (hz t ht) i
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hh
    linear_combination hh)
  exact ⟨funext (fun i => (hcoord i).1),funext (fun i => neg_eq_zero.mp (hcoord i).2)⟩

theorem transport {U W B : ProfileCol K} (h : V.Equation U W B) (hb : B ≠ 0)
    (u w : ProfileCol K) (q : K) (he : V.Equation u w (q • B)) :
    u = q • U ∧ w = q • W := by
  have h0 : V.Equation (u-q • U) (w-q • W) 0 := by
    intro t ht
    have hm := Submodule.sub_mem _ (he t ht) (Submodule.smul_mem _ q (h t ht))
    convert hm using 1
    module
  have hh := V.homogeneous h hb h0
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2⟩

#print axioms unrelated
#print axioms homogeneous
#print axioms transport
end Variation
end Plane
end Axes
end R21.Solo
