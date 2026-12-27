import R21.CYBase

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j k t : Fin 21}
namespace Data
variable (o : Data d c ξ η)

def Solo (o : Data d c ξ η) (i : Fin 21) : Prop :=
  i ∈ c.support ∧ d.V i *ᵥ o.x ≠ 0 ∧ ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ o.x = 0

theorem solo_x (hs : o.Solo i) (X : ProfileCol K) (hw : d.W i = vecMulVec X c.last) :
    Along o.x X := by
  obtain ⟨r,hr⟩ := single_outer c o.x i hs.2.2
  have he : o.x = r • X := by
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ c.last_ne_zero
    have hh := congrArg (fun M : Mat K => M *ᵥ v) hr
    rwa [hw,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      op_smul_eq_smul,dotProduct_comm c.last,hv,one_smul,one_smul] at hh
  exact ⟨r,fun h => o.xn (by rw [he,h,zero_smul]),he⟩

theorem kill (m : Fin 21) (ha : o.a ⬝ᵥ (d.U m *ᵥ η) = 0)
    (w : ProfileCol K) (hw : w ⬝ᵥ (d.U m *ᵥ η) = 0) :
    d.V m *ᵥ (o.J.val *ᵥ w) = 0 := by
  obtain ⟨core,b,z,A,B,hf,ht,ha',hy,hya,hz,hp,_,_,he,_⟩ := o.stable
  have hax : AxisForm (d.rescale o.u) η o.J o.a o.y := fun C hC => (he C).mp hC
  have hl (v : ProfileCol K) (h0 : v ⬝ᵥ (d.U m *ᵥ η) = 0) :
      v ⬝ᵥ ((d.rescale o.u).U m *ᵥ η) = 0 := by
    change v ⬝ᵥ (((↑((o.u m)⁻¹) : K) • d.U m) *ᵥ η) = 0
    rw [smul_mulVec,dotProduct_smul,h0,smul_zero]
  exact zero_read o.hn ((w72_generic_rescale d o.u η).mpr o.hg) core hf ht
    o.J o.a o.y ha' hy hax m (hl _ ha) w (hl _ hw)

include o in
theorem all_nonzero (m : Fin 21) : d.U m *ᵥ η ≠ 0 := by
  obtain ⟨core,_,_,_,_,hf,_⟩ := o.stable
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨r,hr⟩ := (d.rescale o.u).exists_normalizing_row η o.hn h1
  intro h
  have he := hr m
  change r ⬝ᵥ (((↑((o.u m)⁻¹) : K) • d.U m) *ᵥ η) = 1 at he
  rw [smul_mulVec,h,smul_zero,dotProduct_zero] at he
  exact zero_ne_one he

theorem common_a (hk : k ∈ c.support) (he : k ∈ e.support) :
    o.a ⬝ᵥ (d.U k *ᵥ c.first) = 0 := by
  obtain ⟨_,b,_,_,_,_,_,_,_,_,_,_,_,_,_,hab,_⟩ := o.stable
  obtain ⟨v,hv⟩ := b.U_mem (common b c e hk he)
  change vecMulVec b.first v = d.U k at hv
  rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hab,smul_zero]

include o in
theorem fix_on (ht : t ∈ e.support) {v : ProfileCol K} :
    v ⬝ᵥ (d.U t *ᵥ η) = 0 ↔ v ⬝ᵥ (d.U t *ᵥ c.first) = 0 := by
  have hu := o.all_nonzero t
  have hm : ∃ r : K, r ≠ 0 ∧ d.U t *ᵥ η = r • (d.U t *ᵥ c.first) := by
    let r := ((e.last ⬝ᵥ c.first)⁻¹ • e.last) ⬝ᵥ η
    have hh : d.U t *ᵥ η = r • (d.U t *ᵥ c.first) := by
      conv => lhs; lhs; rw [GD.on_e (c := c) ht]
      rw [vecMulVec_mulVec,op_smul_eq_smul]
    exact ⟨r,fun h => hu (by rw [hh,h,zero_smul]),hh⟩
  obtain ⟨r,hr,hh⟩ := hm
  rw [hh,dotProduct_smul,smul_eq_mul,mul_eq_zero]
  exact or_iff_right hr

theorem alone {m : Fin 21} (hm : m ∈ e.support) (ha : o.a ⬝ᵥ (d.U m *ᵥ c.first) = 0) :
    GD.testRow e m ⬝ᵥ o.x = 0 ∧ ∀ w : ProfileCol K, w ⬝ᵥ (d.U m *ᵥ c.first) = 0 →
      GD.testRow e m ⬝ᵥ (o.J.val *ᵥ w) = 0 := by
  have he (w : ProfileCol K) (hw : w ⬝ᵥ (d.U m *ᵥ c.first) = 0) :
      GD.testRow e m ⬝ᵥ (o.J.val *ᵥ w) = 0 := by
    rw [GD.testRow,smul_dotProduct,← dotProduct_mulVec,
      o.kill m ((o.fix_on hm).mpr ha) w ((o.fix_on hm).mpr hw),dotProduct_zero,smul_zero]
  exact ⟨he _ ha,he⟩
end Data
end R21.CY

