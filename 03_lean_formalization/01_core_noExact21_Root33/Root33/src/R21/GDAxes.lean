import R21.GDLast

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j k t r : Fin 21}
variable {e : PhysicalAtom d.rotate.rotate} {l : ProfileCol K}

theorem support_read (a : PhysicalAtom d.rotate) (s : Fin 21) :
    a.last ⬝ᵥ (d.U s *ᵥ a.first) ≠ 0 ↔ s ∈ a.support := by
  change _ ↔ trace (d.U s * vecMulVec a.first a.last) ≠ 0
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem on_e (hr : r ∈ e.support) :
    d.U r = vecMulVec (d.U r *ᵥ c.first) ((e.last ⬝ᵥ c.first)⁻¹ • e.last) := by
  have hε : e.last ⬝ᵥ c.first ≠ 0 := (c.inter_nonempty_iff e).mp (adjacent c e)
  obtain ⟨m,_,hm⟩ := next_row (d := d.rotate) e r hr
  change d.U r = vecMulVec m e.last at hm
  rw [hm,vecMulVec_mulVec,op_smul_eq_smul,smul_vecMulVec,vecMulVec_smul,
    smul_smul,mul_inv_cancel₀ hε,one_smul]

theorem e_kill (hr : r ∈ e.support) (ht : t ∈ e.support) (hrt : r ≠ t)
    (n : ProfileCol K) (hn : d.W t = vecMulVec e.first n) (z : ProfileCol K) :
    n ⬝ᵥ (d.U r *ᵥ z) = 0 := by
  have h0 := e.weighted_product ⟨r,hr⟩ ⟨t,ht⟩
  rw [if_neg (fun h => hrt (congrArg Subtype.val h.symm)),zero_smul] at h0
  have hW : d.W t * d.U r = 0 := (smul_eq_zero.mp h0).resolve_left hr
  have hm : d.W t *ᵥ (d.U r *ᵥ z) = 0 := by rw [mulVec_mulVec,hW,zero_mulVec]
  rw [hn,vecMulVec_mulVec,op_smul_eq_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_right e.first_ne_zero

theorem e_row (c : PhysicalAtom d.rotate) (ht : t ∈ e.support) :
    ∃ n, d.W t = vecMulVec e.first n ∧ n ⬝ᵥ (d.U t *ᵥ c.first) ≠ 0 := by
  obtain ⟨n,hn⟩ := e.U_mem ht
  change vecMulVec e.first n = d.W t at hn
  refine ⟨n,hn.symm,?_⟩
  intro hz
  have hne : d.W t * d.U t ≠ 0 := e.product_ne_zero ht
  apply hne
  conv => lhs; rhs; rw [on_e (c := c) ht]
  rw [← hn,vecMulVec_mul_vecMulVec,hz,zero_smul,vecMulVec_zero]

noncomputable def testRow (e : PhysicalAtom d.rotate.rotate) (k : Fin 21) : ProfileCol K :=
  (e.last ⬝ᵥ (d.V k *ᵥ e.first))⁻¹ • (e.last ᵥ* d.V k)

theorem testRow_one (he : k ∈ e.support) : testRow e k ⬝ᵥ e.first = 1 := by
  rw [testRow,smul_dotProduct,← dotProduct_mulVec,smul_eq_mul]
  exact inv_mul_cancel₀ ((support_read (d := d.rotate) e k).mpr he)

namespace Column
variable (o : Column d c ξ i j η)

theorem unit_action (he : k ∈ e.support)
    (ha : o.a ⬝ᵥ (d.U k *ᵥ η) = 0)
    (q : K) (hq : q ≠ 0) (hJl : o.J.val *ᵥ l = q • e.first) :
    l ⬝ᵥ (d.U k *ᵥ c.first) ≠ 0 ∧ d.V k *ᵥ o.x = 0 ∧
    ∀ w : ProfileCol K, d.V k *ᵥ (o.J.val *ᵥ w) =
      ((w ⬝ᵥ (d.U k *ᵥ c.first)) / (l ⬝ᵥ (d.U k *ᵥ c.first)) * q) • (d.V k *ᵥ e.first) := by
  have hb (w : ProfileCol K) (hw : w ⬝ᵥ (d.U k *ᵥ c.first) = 0) :
      d.V k *ᵥ (o.J.val *ᵥ w) = 0 := by
    apply o.dense_in _ _ ha
    conv => lhs; rhs; lhs; rw [on_e (c := c) he]
    rw [vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hw,smul_zero]
  have hl : l ⬝ᵥ (d.U k *ᵥ c.first) ≠ 0 := by
    intro hz
    have hh := hb _ hz
    rw [hJl,mulVec_smul] at hh
    apply (support_read (d := d.rotate) e k).mpr he
    change e.last ⬝ᵥ (d.V k *ᵥ e.first) = 0
    rw [(smul_eq_zero.mp hh).resolve_left hq,dotProduct_zero]
  refine ⟨hl,o.dense_in _ _ ha ha,?_⟩
  intro w
  let m := (w ⬝ᵥ (d.U k *ᵥ c.first))/(l ⬝ᵥ (d.U k *ᵥ c.first))
  have hh := hb (w - m • l) (by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hl,sub_self])
  rw [mulVec_sub,mulVec_smul,hJl,mulVec_sub,mulVec_smul,mulVec_smul,smul_smul] at hh
  exact sub_eq_zero.mp hh

end Column
end R21.GD

