import R21.CYForce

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

theorem repeated (hij : i ≠ j)
    (hi : d.U i *ᵥ η ∈ K ∙ X) (hj : d.U j *ᵥ η ∈ K ∙ X)
    (hui : d.V i ∈ fixedColumnSpace (Q := Fin 3) Y)
    (hvj : d.V j ∈ fixedColumnSpace (Q := Fin 3) Y)
    (hy : Y ≠ 0) (hne : ¬ ∃ q : K, Y = q • η) : X ∈ K ∙ o.y := by
  obtain ⟨u,hu⟩ := hui
  obtain ⟨v,hv⟩ := hvj
  change vecMulVec Y u = d.V i at hu
  change vecMulVec Y v = d.V j at hv
  have hli := o.row_pair hij hi hj u v hu.symm hv.symm
  have hax := o.active_pair hij hi hj u v hu.symm hv.symm hy
  obtain ⟨_,_,z,A,B,_,_,_,_,hya,_,hp,hB,hobs,_⟩ := o.stable
  let D := d.rescale o.u
  have relation (m : Fin 21) (hm : d.U m *ᵥ η ∈ K ∙ X) :
      ∃ s : K, s ≠ 0 ∧ D.U m *ᵥ η = s • X := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
    have hr0 : r ≠ 0 := fun h => o.all_nonzero m (by rw [← hr,h,zero_smul])
    refine ⟨_,mul_ne_zero (Units.ne_zero (o.u m)⁻¹) hr0,?_⟩
    change ((↑((o.u m)⁻¹) : K) • d.U m) *ᵥ η = _
    rw [smul_mulVec,← hr,smul_smul]
  have hfy : o.h ⬝ᵥ Y = 0 → o.f ⬝ᵥ Y ≠ 0 := by
    intro h h'
    exact hne (two_q_annihilators_detect_line η _ _ _ o.hn hp.1 hp.2.1 hp.2.2.1
      (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]))
  have eq (m : Fin 21) (r : ProfileCol K) (hm : d.U m *ᵥ η ∈ K ∙ X)
      (hr : vecMulVec Y r = d.V m) :
      ∃ k : K, ∀ w : ProfileCol K, (o.h ⬝ᵥ Y)*((r ᵥ* o.J.val) ⬝ᵥ w) +
        (o.y ⬝ᵥ w)*((o.f ⬝ᵥ Y)*((r ᵥ* o.J.val) ⬝ᵥ o.a)) = (w ⬝ᵥ X)*k := by
    obtain ⟨s,_,hs⟩ := relation m hm
    refine ⟨s * z.val m,?_⟩
    intro w
    have hh := hp.2.2.2 m w
    rw [show D.V m = _ from hr.symm,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
      op_smul_eq_smul,dotProduct_smul,dotProduct_smul,hs,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,dotProduct_mulVec,dotProduct_mulVec] at hh
    linear_combination hh
  obtain ⟨s,hs⟩ := eq i u hi hu
  obtain ⟨r,hr⟩ := eq j v hj hv
  obtain ⟨w,hw⟩ : ∃ w, B w ≠ 0 := by
    by_contra! hall
    exact hB (LinearMap.ext hall)
  apply force_axis X o.y o.a _ _ _ _ _ _ hax hli hfy hs hr hya (B w).val
    (fun h => hw (Subtype.ext h)) (B w).property
  intro h0 hu' hv'
  have kill (m : Fin 21) (q : ProfileCol K) (hm : d.U m *ᵥ η ∈ K ∙ X)
      (hq : vecMulVec Y q = d.V m) (he : (q ᵥ* o.J.val) ⬝ᵥ o.a = 0) :
      (q ᵥ* o.J.val) ⬝ᵥ (B w).val = 0 := by
    obtain ⟨k,hk,heq⟩ := relation m hm
    have hh := hobs w m
    rw [show D.V m = _ from hq.symm,vecMulVec_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,op_smul_eq_smul,heq] at hh
    simp only [dotProduct_smul,dotProduct_mulVec q,he,h0,smul_eq_mul,zero_mul,mul_zero,
      zero_add,add_zero] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero hk hax))).resolve_right (hfy h0)
  exact ⟨kill i u hi hu hu',kill j v hj hv hv'⟩

end Data
end R21.CY

