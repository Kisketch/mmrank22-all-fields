import R21.CYData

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

theorem live_at [IsAlgClosed K] (hk : k ∈ c.support) (he : k ∈ e.support)
    (hs : c.last ⬝ᵥ o.y ≠ 0) :
    ∃ t ∈ e.support, t ≠ k ∧ o.a ⬝ᵥ (d.U t *ᵥ c.first) = 0 := by
  obtain ⟨core,b,z,A,B,hf,ht,ha,hy,hya,hz,hp,hB,hAB,hE,hab,hbx,_,_,_,_,_,h0⟩ := o.stable
  let D := d.rescale o.u
  let C := shifted c o.u
  let E := thirdShift e o.u
  have hax : AxisForm D η o.J o.a o.y := fun X hX => (hE X).mp hX
  have hg := (w72_generic_rescale d o.u η).mpr o.hg
  have hsy : C.last ⬝ᵥ o.y ≠ 0 := hs
  have hk' : k ∈ C.support := by rw [shifted_support];exact hk
  have hY : D.U ξ *ᵥ η ∈ K ∙ o.y := by
    change ((↑((o.u ξ)⁻¹) : K) • d.U ξ) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ o.hyξ
  have hsY : C.last ⬝ᵥ (D.U ξ *ᵥ η) ≠ 0 := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp o.hyξ
    have hr0 : r ≠ 0 := fun h => o.hξ (by rw [← hr,h,zero_smul])
    change C.last ⬝ᵥ (((↑((o.u ξ)⁻¹) : K) • d.U ξ) *ᵥ η) ≠ 0
    rw [smul_mulVec,← hr,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero hr0 hsy)
  obtain ⟨_,t,_,_,htE,htk,_,hat,_⟩ := live_geometry o.hn hg core hf ht o.J o.a o.y ha hy hax
    (b.rescale o.u) C E hbx hk' he ξ hY hsY
  change t ∈ e.support at htE
  refine ⟨t,htE,htk,(o.fix_on htE).mp ?_⟩
  change o.a ⬝ᵥ (((↑((o.u t)⁻¹) : K) • d.U t) *ᵥ η) = 0 at hat
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul] at hat
  exact (mul_eq_zero.mp hat).resolve_left (Units.ne_zero _)

theorem double [IsAlgClosed K] (hk : k ∈ c.support) (he : k ∈ e.support)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hij : i ≠ j)
    (hxi : d.V i *ᵥ o.x ≠ 0) (hxj : d.V j *ᵥ o.x ≠ 0) :
    c.last ⬝ᵥ o.y ≠ 0 ∧ ∃ t ∈ e.support, t ≠ k ∧ o.a ⬝ᵥ (d.U t *ᵥ c.first) = 0 := by
  obtain ⟨core,b,z,A,B,hf,ht,ha,hy,hya,hz,hp,hB,hAB,hE,hab,hbx,_,_,_,_,_,h0⟩ := o.stable
  have hh : o.h ⬝ᵥ c.first ≠ 0 := by
    intro h
    obtain ⟨m,_,_,_,_,_,hu⟩ := h0 c h
    exact hij ((hu i hi hxi).trans (hu j hj hxj).symm)
  let D := d.rescale o.u
  let C := shifted c o.u
  let E := thirdShift e o.u
  have hax : AxisForm D η o.J o.a o.y := fun X hX => (hE X).mp hX
  have hg := (w72_generic_rescale d o.u η).mpr o.hg
  have hi' : i ∈ C.support := by rw [shifted_support];exact hi
  have hj' : j ∈ C.support := by rw [shifted_support];exact hj
  have hk' : k ∈ C.support := by rw [shifted_support];exact hk
  obtain ⟨_,hsy,_⟩ := GD.visibility o.hn hg core hf ht o.J o.a o.y o.h o.f ha hy hax z.val hp
    (b.rescale o.u) C hab hbx hh hi' hj' hij hxi hxj
  exact ⟨hsy,o.live_at hk he hsy⟩

theorem cross_rows (hk : k ∈ c.support) (he : k ∈ e.support)
    (ht : t ∈ e.support) (htk : t ≠ k) (hat : o.a ⬝ᵥ (d.U t *ᵥ c.first) = 0) :
    LinearIndependent K ![d.U t *ᵥ c.first,d.U k *ᵥ c.first] ∧
    LinearIndependent K ![GD.testRow e t,GD.testRow e k] := by
  have hsk := (GD.support_read c k).mpr hk
  have hst := GD.other_kill hk he ht htk c.first
  have hu : d.U t *ᵥ c.first ≠ 0 := by
    obtain ⟨_,_,hn⟩ := GD.e_row c ht
    exact fun hz => hn (by rw [hz,dotProduct_zero])
  have h0 := (o.alone he (o.common_a hk he)).2
  have h1 := (o.alone ht hat).2 c.last hst
  have hz : GD.testRow e k ⬝ᵥ (o.J.val *ᵥ c.last) ≠ 0 := by
    intro hz
    let f := (↑(o.J⁻¹) : Mat K) *ᵥ e.first
    let r := (f ⬝ᵥ (d.U k *ᵥ c.first))/(c.last ⬝ᵥ (d.U k *ᵥ c.first))
    have hh := h0 (f - r • c.last) (by
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hsk).symm)
    rw [mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,hz,smul_zero,sub_zero,
      show o.J.val *ᵥ f = e.first by unfold f;rw [mulVec_mulVec,Units.mul_inv,one_mulVec],
      GD.testRow_one he] at hh
    exact one_ne_zero hh
  constructor
  · rw [linearIndependent_fin2]
    refine ⟨fun (h : d.U k *ᵥ c.first = 0) => hsk (by rw [h,dotProduct_zero]),?_⟩
    intro q hq
    change q • (d.U k *ᵥ c.first) = d.U t *ᵥ c.first at hq
    rw [← hq,dotProduct_smul,smul_eq_mul] at hst
    exact hu (by rw [← hq,(mul_eq_zero.mp hst).resolve_right hsk,zero_smul])
  rw [linearIndependent_fin2]
  refine ⟨fun (h : GD.testRow e k = 0) => hz (by rw [h,zero_dotProduct]),?_⟩
  intro q hq
  change q • GD.testRow e k = GD.testRow e t at hq
  rw [← hq,smul_dotProduct,smul_eq_mul] at h1
  have hh := GD.testRow_one ht
  rw [← hq,(mul_eq_zero.mp h1).resolve_right hz,zero_smul,zero_dotProduct] at hh
  exact zero_ne_one hh

end Data
end R21.CY

