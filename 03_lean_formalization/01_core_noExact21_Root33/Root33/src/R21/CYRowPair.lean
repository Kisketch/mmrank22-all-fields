import R21.CYCommon
import R21.CYRow

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j : Fin 21} {X Y : ProfileCol K}
namespace Data
variable (o : Data d c ξ η)
theorem row_pair (hij : i ≠ j)
    (hi : d.U i *ᵥ η ∈ K ∙ X) (hj : d.U j *ᵥ η ∈ K ∙ X)
    (u v : ProfileCol K) (hui : d.V i = vecMulVec Y u) (hvj : d.V j = vecMulVec Y v) :
    LinearIndependent K ![u ᵥ* o.J.val,v ᵥ* o.J.val] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hli,_⟩ := o.stable
  let D := d.rescale o.u
  let Q := D.toCoefficients.physicalContraction η
  let g : Fin 2 → Fin 21 := ![i,j]
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (hij h) | exact False.elim (hij h.symm)
  have hq : LinearIndependent K ![Q i,Q j] := by
    rw [← show Q ∘ g = ![Q i,Q j] by funext a;fin_cases a <;> rfl]
    exact hli.comp g hg
  have rel (m : Fin 21) (hm : d.U m *ᵥ η ∈ K ∙ X) :
      ∃ a : K, a ≠ 0 ∧ D.U m *ᵥ η = a • X := by
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
    have hn : z ≠ 0 := fun h => o.all_nonzero m (by rw [← hz,h,zero_smul])
    refine ⟨_,mul_ne_zero (Units.ne_zero (o.u m)⁻¹) hn,?_⟩
    change ((↑((o.u m)⁻¹) : K) • d.U m) *ᵥ η = _
    rw [smul_mulVec,← hz,smul_smul]
  obtain ⟨a,ha,he⟩ := rel i hi
  obtain ⟨b,hb,hf⟩ := rel j hj
  rw [linearIndependent_fin2]
  constructor
  · intro h
    change v ᵥ* o.J.val = 0 at h
    have hh := congrArg (fun w => w ᵥ* (↑(o.J⁻¹) : Mat K)) h
    rw [vecMul_vecMul,Units.mul_inv,vecMul_one,zero_vecMul] at hh
    exact o.v_ne j (by rw [hvj,hh,vecMulVec_zero])
  intro r hr
  change r • (v ᵥ* o.J.val) = u ᵥ* o.J.val at hr
  have hh := congrArg (fun w => w ᵥ* (↑(o.J⁻¹) : Mat K)) hr
  rw [smul_vecMul,vecMul_vecMul,vecMul_vecMul,Units.mul_inv,vecMul_one,vecMul_one] at hh
  apply (linearIndependent_fin2.mp hq).2 (a*r/b)
  change (a*r/b) • Q j = Q i
  apply LinearMap.ext
  intro T
  change (a*r/b) • (d.V j *ᵥ (T *ᵥ (D.U j *ᵥ η))) = d.V i *ᵥ (T *ᵥ (D.U i *ᵥ η))
  rw [he,hf,hui,hvj,← hh,mulVec_smul,mulVec_smul,mulVec_smul,mulVec_smul,
    smul_smul,div_mul_cancel₀ _ hb,vecMulVec_smul,smul_mulVec,smul_smul]

theorem fixed_kill (i : Fin 21) (h : o.a ⬝ᵥ X = 0)
    (hi : d.U i *ᵥ η ∈ K ∙ X) (v : ProfileCol K) (hv : v ⬝ᵥ X = 0) :
    d.V i *ᵥ (o.J.val *ᵥ v) = 0 := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
  exact o.kill i (by rw [← hr,dotProduct_smul,h,smul_zero]) _
    (by rw [← hr,dotProduct_smul,hv,smul_zero])

theorem active_pair (hij : i ≠ j)
    (hi : d.U i *ᵥ η ∈ K ∙ X) (hj : d.U j *ᵥ η ∈ K ∙ X)
    (u v : ProfileCol K) (hui : d.V i = vecMulVec Y u) (hvj : d.V j = vecMulVec Y v)
    (hy : Y ≠ 0) : o.a ⬝ᵥ X ≠ 0 := by
  have hX : X ≠ 0 := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hi
    exact fun h => o.all_nonzero i (by rw [← hr,h,smul_zero])
  intro ha
  have h (w : ProfileCol K) (hw : X ⬝ᵥ w = 0) :
      (u ᵥ* o.J.val) ⬝ᵥ w = 0 ∧ (v ᵥ* o.J.val) ⬝ᵥ w = 0 := by
    rw [dotProduct_comm] at hw
    have h1 := o.fixed_kill i ha hi w hw
    have h2 := o.fixed_kill j ha hj w hw
    rw [hui,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_mulVec] at h1
    rw [hvj,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_mulVec] at h2
    exact ⟨(smul_eq_zero.mp h1).resolve_right hy,(smul_eq_zero.mp h2).resolve_right hy⟩
  have hd := finrank_coordinateHyperplane_add_one X hX
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (coordinateHyperplane X) = 2 := Nat.add_right_cancel hd
  obtain ⟨l,hl,r,hr,hli⟩ := independent_in_plane _ h2.ge
  obtain ⟨a,ha'⟩ := two_q_annihilators_detect_line X l r _ hX hl hr hli (h _ hl).1 (h _ hr).1
  obtain ⟨b,hb⟩ := two_q_annihilators_detect_line X l r _ hX hl hr hli (h _ hl).2 (h _ hr).2
  have hp := o.row_pair hij hi hj u v hui hvj
  have hb0 : b ≠ 0 := fun h => hp.ne_zero 1 (show v ᵥ* o.J.val = 0 from by rw [hb,h,zero_smul])
  exact (linearIndependent_fin2.mp hp).2 (a/b) (show (a/b) • (v ᵥ* o.J.val) = u ᵥ* o.J.val by
    rw [ha',hb,smul_smul,div_mul_cancel₀ _ hb0])
end Data
end R21.CY

