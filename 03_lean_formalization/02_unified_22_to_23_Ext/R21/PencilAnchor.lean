import R21.PStrictSupport
import R21.PencilPoint
set_option autoImplicit false
set_option maxHeartbeats 700000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem axis_band (d : Alg21 K) (η : ProfileCol K)
    (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0)
    (h : AxisForm d η J a y) :
    ∃ x z : ProfileCol K, LinearIndependent K ![x,z] ∧
      vecMulVec x a ∈ traceComplement (envelope d η) ∧
      vecMulVec z a ∈ traceComplement (envelope d η) := by
  let F := coordinateHyperplane y
  have hF : 2 ≤ finrank K F := by
    have hh := finrank_coordinateHyperplane_add_one y hy
    rw [Fintype.card_fin] at hh
    change finrank K F + 1 = 3 at hh
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hF
  let f := J.val.mulVecLin.comp F.subtype
  have hf : Function.Injective f := by
    intro x z he
    change J.val *ᵥ x.val = J.val *ᵥ z.val at he
    apply Subtype.ext
    simpa only [mulVec_mulVec,Units.inv_mul,one_mulVec] using
      congrArg (fun t => (↑(J⁻¹) : Mat K) *ᵥ t) he
  have hi : LinearIndependent K (fun i => f (v i)) := hv.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hp (x : F) : vecMulVec (f x) a ∈ traceComplement (envelope d η) := by
    apply (mem_traceComplement _ _).mpr
    intro C hc
    obtain ⟨hs,hr⟩ := h C hc
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hr
    change trace (vecMulVec (J.val *ᵥ x.val) a * C) = 0
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,mulVec_mulVec,dotProduct_comm,
      Matrix.dotProduct_mulVec,← mulVec_transpose,hs,← hk,smul_dotProduct]
    have ht : y ⬝ᵥ x.val = 0 := x.property
    rw [ht,smul_zero]
  refine ⟨f (v 0),f (v 1),?_,hp _,hp _⟩
  have he : ![f (v 0),f (v 1)] = (fun i => f (v i)) := by funext i;fin_cases i <;> rfl
  rw [he];exact hi

theorem anchor_of_pencil [IsAlgClosed K] (d : Alg21 K)
    (η : ProfileCol K) (hn : η ≠ 0) (hg : W72Generic d η) (u : Fin 21 → Kˣ)
    (c : (d.rescale u).NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hj : J.val ∈ pencil (d.rescale u) η)
    (hr : vecMulVec (J.val *ᵥ a) y ∈ pencil (d.rescale u) η) :
    ∃ b : PhysicalAtom d, ∀ i ∈ b.support, a ⬝ᵥ ((d.rescale u).U i *ᵥ η) = 0 := by
  let e := d.rescale u
  have hg' : W72Generic e η := (w72_generic_rescale d u η).mpr hg
  have he : (profile e η).2.1 = 4 := by rw [profile_preserved,ht]
  have h := axis_of_pencil e η hn J a y hy hj hr
  obtain ⟨x,z,hi,hx,hz⟩ := axis_band e η J a y hy h
  have hli := full_sand e η (tight_band e η hn c hf he a x z ha hi hx hz).1
  obtain ⟨p,s,hp,hkill⟩ := pencil_point d η hn u c hf ht J a y ha hy hj hr
  have hl : labels e p s = labels d p s := d.gamma_rescale_support u _
  have hc : (labels e p s).ncard = 3 := by
    apply strict_support e η hg' J (fun C hC => (h C hC).1) hli p s (hp.rescale u)
    rw [hl]
    exact fun i hi' => vanish_of_band e η hn c hf he a x z ha hi hx hz i (hkill i hi')
  rw [hl] at hc
  exact ⟨⟨p,s,hp.1,hp.2.1,hc⟩,hkill⟩

#print axioms axis_band
#print axioms anchor_of_pencil
end R21.Pure
