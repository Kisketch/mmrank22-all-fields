import R21.GDColumn

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j k t : Fin 21}
namespace Column
variable (o : Column d c ξ i j η)
noncomputable abbrev x := o.J.val *ᵥ o.a

theorem xn : o.x ≠ 0 := by
  intro he
  exact o.hxi (by change d.V i *ᵥ o.x = 0;rw [he,mulVec_zero])

theorem both (e : PhysicalAtom d.rotate.rotate) (hk : k ∈ c.support) (he : k ∈ e.support)
    (w : firstD (d.rescale o.u) η) (hw : w.val k = 0)
    (hfree : ∀ z, input (d.rescale o.u) η z * w.val = 0 → z = 0) :
    w.val i ≠ 0 ∧ w.val j ≠ 0 := by
  let b := o.b.rescale o.u
  let C := shifted c o.u
  have hb := common o.b c e hk he
  have hb' : k ∈ b.support := by
    rw [show b.support = o.b.support from d.gamma_rescale_support o.u o.b.test]
    exact hb
  have hik : i ≠ k := by rintro rfl;exact o.hxi (kill_shared o.b hb o.hbx)
  have hjk : j ≠ k := by rintro rfl;exact o.hxj (kill_shared o.b hb o.hbx)
  have hc : k ∈ C.support := by rw [shifted_support];exact hk
  have hi : i ∈ C.support := by rw [shifted_support];exact o.hi
  have hj : j ∈ C.support := by rw [shifted_support];exact o.hj
  exact ⟨visible_word o.hn o.core o.hf o.ht o.J o.a o.y o.ha o.hy o.hax b C o.hab hc hb' hi hj hik o.hij o.hxj w hw hfree,
    visible_word o.hn o.core o.hf o.ht o.J o.a o.y o.ha o.hy o.hax b C o.hab hc hb' hj hi hjk o.hij.symm o.hxi w hw hfree⟩

theorem row (e : PhysicalAtom d.rotate.rotate) (hk : k ∈ c.support) (he : k ∈ e.support)
    (w : firstD (d.rescale o.u) η) (hw : w.val k = 0)
    (hfree : ∀ z, input (d.rescale o.u) η z * w.val = 0 → z = 0)
    (l : ProfileCol K) (hl : l ≠ 0) (hl' : c.last ᵥ* sliceMap (d.rescale o.u) η w l = 0) :
    l ⬝ᵥ ((d.rescale o.u).U i *ᵥ η) = 0 ∧ l ⬝ᵥ ((d.rescale o.u).U j *ᵥ η) = 0 ∧
    ∃ q : K, q ≠ 0 ∧ o.J.val *ᵥ l = q • e.first := by
  let C := shifted c o.u
  let E := thirdShift e o.u
  have hc : k ∈ C.support := by rw [shifted_support];exact hk
  have hi : i ∈ C.support := by rw [shifted_support];exact o.hi
  have hj : j ∈ C.support := by rw [shifted_support];exact o.hj
  obtain ⟨wi,wj⟩ := o.both e hk he w hw hfree
  have hi' := row_vanish C w l hl' hi wi
  have hj' := row_vanish C w l hl' hj wj
  have hr := row_preimage o.hn o.J o.a o.y o.hax C E hc he w hw
  obtain ⟨q,hq⟩ := two_q_annihilators_detect_line l _ _ _ hl hi' hj' o.hind
    (row_vanish C w _ hr hi wi) (row_vanish C w _ hr hj wj)
  have ht : e.first = q • (o.J.val *ᵥ l) := by
    change E.first = _
    rw [← mulVec_smul,← hq,mulVec_mulVec,Units.mul_inv,one_mulVec]
  have hq0 : q ≠ 0 := fun hz => e.first_ne_zero (by rw [ht,hz,zero_smul])
  exact ⟨hi',hj',q⁻¹,inv_ne_zero hq0,by rw [ht,inv_smul_smul₀ hq0]⟩

def Linked (o : Column d c ξ i j η) (e : PhysicalAtom d.rotate.rotate)
    (t : Fin 21) (l : ProfileCol K) : Prop :=
  let D := d.rescale o.u
  let n := (D.U t *ᵥ η) ᵥ* (↑(o.J⁻¹) : Mat K)
  t ∈ e.support ∧ o.a ⬝ᵥ (D.U t *ᵥ η) = 0 ∧ c.last ⬝ᵥ (D.U t *ᵥ η) = 0 ∧
    n ⬝ᵥ e.first ≠ 0 ∧ n ⬝ᵥ o.x = 0 ∧
    d.V t = vecMulVec ((n ⬝ᵥ e.first)⁻¹ • (d.V t *ᵥ e.first)) n ∧
    l ⬝ᵥ o.y = 0 ∧ l ⬝ᵥ (D.U i *ᵥ η) = 0 ∧ l ⬝ᵥ (D.U j *ᵥ η) = 0 ∧
    ∃ q : K, q ≠ 0 ∧ o.J.val *ᵥ l = q • e.first

include o in
theorem identify [IsAlgClosed K] (e : PhysicalAtom d.rotate.rotate)
    (hk : k ∈ c.support) (he : k ∈ e.support) :
    ∃ t G l, t ≠ k ∧ Identifies d e t G l ∧ o.Linked e t l := by
  let D := d.rescale o.u
  let C := shifted c o.u
  let E := thirdShift e o.u
  let b := o.b.rescale o.u
  have hc : k ∈ C.support := by rw [shifted_support];exact hk
  have hy : D.U ξ *ᵥ η ∈ Submodule.span K {o.y} := by
    change ((↑((o.u ξ)⁻¹) : K) • d.U ξ) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ o.hY
  have hsy : C.last ⬝ᵥ (D.U ξ *ᵥ η) ≠ 0 := by
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp o.hY
    have hq0 : q ≠ 0 := fun h0 => o.hY0 (by rw [← hq,h0,zero_smul])
    change c.last ⬝ᵥ (((↑((o.u ξ)⁻¹) : K) • d.U ξ) *ᵥ η) ≠ 0
    rw [smul_mulVec,← hq,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero hq0 o.hsy)
  have hg := (w72_generic_rescale d o.u η).mpr o.hg
  obtain ⟨w,t,hw,hwf,htE,htk,_,hat,hnt,hnx,hvt⟩ :=
    live_geometry o.hn hg o.core o.hf o.ht o.J o.a o.y o.ha o.hy o.hax b C E o.hbx hc he ξ hy hsy
  let n := (D.U t *ᵥ η) ᵥ* (↑(o.J⁻¹) : Mat K)
  let v := (n ⬝ᵥ e.first)⁻¹ • (d.V t *ᵥ e.first)
  obtain ⟨l,hsq,hl,hcmp⟩ := read_single o.hn o.core o.hf o.ht o.J o.a o.y o.ha o.hy o.hax
    b C E hc he htE htk hat w hw hwf o.hli v hvt
  have hid := identify_row o.hn o.u e w hwf l t (n ⬝ᵥ e.first)⁻¹ (inv_ne_zero hnt) hcmp
  have hs := (erase_square o.hn o.core o.hf o.ht o.J o.a o.y o.ha o.hy o.hax
    b C E hc he htE htk hat w hw hwf).1
  exact ⟨t,_,l,htk,hid,htE,hat,hs,hnt,hnx,hvt,
    upright o.hn o.J o.a o.y o.ha o.hy o.hax w hwf l _ hat hsq,
    o.row e hk he w hw hwf l hid.1 hl⟩

end Column
end R21.GD

