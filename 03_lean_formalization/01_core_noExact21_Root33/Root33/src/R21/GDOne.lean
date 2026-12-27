import R21.GDMix

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

theorem active_r (o : Column d c ξ i j η) (ho : o.Linked e A.t A.l) :
    o.a ⬝ᵥ ((d.rescale o.u).U A.r *ᵥ η) ≠ 0 := by
  obtain ⟨k,hk,hk1,hk2,he⟩ := last_live o.hn o.core o.hf (thirdShift e o.u) o.a o.ha A.he
    ((o.from_normal _ _).mpr (o.common_zero A.hk A.he)) ho.2.1
  have hkr := three_support (d := d.rotate) e A.he A.ht A.hr A.htk.symm A.hrk.symm A.hrt.symm
    k hk hk1 hk2
  rwa [hkr] at he

theorem slice_read (o : Column d c ξ i j η) (w : firstD (d.rescale o.u) η)
    (m : Fin 21) (a : ProfileCol K) :
    (o.u m : K) * trace (d.W m * sliceMap (d.rescale o.u) η w a) =
      (a ⬝ᵥ ((d.rescale o.u).U m *ᵥ η)) * w.val m := by
  have hh : (d.rescale o.u).toCoefficients.gamma (sliceMap (d.rescale o.u) η w a) m =
      (a ⬝ᵥ ((d.rescale o.u).U m *ᵥ η)) * w.val m := by
    rw [sliceMap,LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,
      Coefficients.alpha_hyperplaneInput_apply]
  change trace (((o.u m : K) • d.W m) * _) = _ at hh
  rwa [Matrix.smul_mul,trace_smul,smul_eq_mul] at hh

theorem slice_zero (o : Column d c ξ i j η) (ho : o.Linked e A.t A.l)
    (w : firstD (d.rescale o.u) η) :
    ∀ a, trace (d.W A.r * sliceMap (d.rescale o.u) η w a) = 0 := by
  have hact := active_r o ho
  obtain ⟨_,_,_,_,_,_,hl,_,_,q,hq,hJl⟩ := ho
  obtain ⟨z,hz⟩ := block_top (d.rescale o.u) η o.hn o.J o.a o.y o.hy o.hax w
  let X := sliceMap (d.rescale o.u) η w o.a
  change X * o.J.val = z • vecMulVec o.y o.y at hz
  have hh := congrArg (fun M : Mat K => M *ᵥ A.l) hz
  rw [← mulVec_mulVec,hJl,mulVec_smul,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
    dotProduct_comm o.y,hl,zero_smul,smul_zero] at hh
  have he := (smul_eq_zero.mp hh).resolve_left hq
  have hr : trace (d.W A.r * X) = 0 := by
    obtain ⟨v,hv⟩ := e.U_mem A.hr
    change vecMulVec e.first v = d.W A.r at hv
    rw [← hv,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,he,dotProduct_zero]
  have h1 := slice_read o w A.r o.a
  rw [show trace (d.W A.r * sliceMap (d.rescale o.u) η w o.a) = 0 from hr,mul_zero] at h1
  have h2 := (mul_eq_zero.mp h1.symm).resolve_left hact
  intro a
  have h3 := slice_read o w A.r a
  rw [h2,mul_zero] at h3
  exact (mul_eq_zero.mp h3).resolve_left (Units.ne_zero _)

theorem no_one [IsAlgClosed K] (θ : ProfileCol K) (hθ : θ ≠ 0) (hR : Rich d.rotate.rotate θ)
    {m : Fin 21} (hm : b.Mix m) (hu : ∀ k, b.Mix k → k = m) : False := by
  obtain ⟨η,_,h⟩ := b.good 1 one_ne_zero
  let o := (b.point h).o
  have ho : o.Linked e A.t A.l := (b.point h).ho
  have hout := outside_read (d := d.rotate) hθ c e o.b A.k A.he hR m (b.off_e hm)
  obtain ⟨g,_,hgm,hgT,_,_⟩ := two_independent_dual_rows _ _ hout
  change g ⬝ᵥ (d.W m *ᵥ θ) = 1 at hgm
  obtain ⟨w,hw⟩ := free_word _ η o.hn o.core o.hf o.ht (o.b.rescale o.u)
  let X := sliceMap (d.rescale o.u) η w
  obtain ⟨r,hr,hx⟩ := on_x o.hn o.J o.a o.y o.ha o.hy o.hax w hw
  obtain ⟨u,_,_,hu',_,he,_⟩ := C.motion o ho
  have hs (a) : X a *ᵥ C.x = (u⁻¹ * (r * (a ⬝ᵥ o.y))) • o.y := by
    have h0 : X a *ᵥ o.x = _ := hx a
    rw [he,mulVec_smul] at h0
    rw [← smul_smul,← h0,inv_smul_smul₀ hu']
  have hl : A.l ⬝ᵥ o.y = 0 := ho.2.2.2.2.2.2.1
  have h0 := b.one_trace hm hu (X A.l) (by rw [hs,hl,mul_zero,mul_zero,zero_smul,dotProduct_zero])
    (slice_zero o ho w A.l)
  have h1 := slice_read o w m A.l
  rw [show trace (d.W m * sliceMap (d.rescale o.u) η w A.l) = 0 from h0,mul_zero] at h1
  have hne := h.2.2 m (fun hz => hm.1.2.2 (DFunLike.congr_fun hz _))
  have hw0 := (mul_eq_zero.mp h1.symm).resolve_left (mt (o.from_normal _ _).mp hne)
  have hx0 := slice_read o w m o.a
  rw [hw0,mul_zero] at hx0
  have hma : trace (d.W m * X o.a) = 0 := (mul_eq_zero.mp hx0).resolve_left (Units.ne_zero _)
  have hra : trace (d.W A.r * X o.a) = 0 := slice_zero o ho w o.a
  have hsa : A.s ⬝ᵥ (X o.a *ᵥ C.x) ≠ 0 := by
    obtain ⟨v,hv,hvs⟩ := A.hs
    rw [hs,hvs,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,dotProduct_comm o.a]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hu') (mul_ne_zero hr o.hya)) (mul_ne_zero hv o.hsy)
  let Y := vecMulVec θ g
  let z := (A.s ⬝ᵥ (Y *ᵥ C.x))/(A.s ⬝ᵥ (X o.a *ᵥ C.x))
  have hY : trace (d.W A.r * Y) = 0 := by
    obtain ⟨v,hv⟩ := e.U_mem A.hr
    change vecMulVec e.first v = d.W A.r at hv
    unfold Y
    rw [← hv,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,dotProduct_comm e.first,hgT,smul_zero]
  have hf := b.one_trace hm hu (Y - z • X o.a)
    (by rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hsa).symm)
    (by rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hY,hra,smul_zero,sub_zero])
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hma,smul_zero,sub_zero] at hf
  unfold Y at hf
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,hgm] at hf
  exact one_ne_zero hf

end Axes
end Chart
end Coords
end R21.GD

