import R21.HKillMixed
import R21.HTraceAffine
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

theorem readout [IsAlgClosed K] (hη : V.P η) :
    ∃ M : Mat K, M *ᵥ A.x = d.U ξ *ᵥ η ∧ mixedSum F (d.toCoefficients.gamma M) = 0 := by
  obtain ⟨_,hg,_,H,E,_,⟨a,b,_,_,hs⟩,_⟩ := V.valid η hη
  let D := d.rescale H.u
  obtain ⟨w,hw⟩ := free_word D η H.hn H.core H.hf H.ht (H.b.rescale H.u)
  let C := sliceMap D η w
  have ha : H.a ≠ 0 := fun h => H.ha (by rw [h,dotProduct_zero])
  obtain ⟨k,hk,hcx⟩ := on_x H.hn H.J H.a H.y ha H.y_ne H.hax w hw
  obtain ⟨q,hq,hx⟩ := H.x_fixed A.x A.hx A.hW
  change H.J.val *ᵥ H.a = q • A.x at hx
  have he (u : ProfileCol K) : C u *ᵥ A.x = ((k * (u ⬝ᵥ H.y))/q) • H.y := by
    have hh := hcx u
    rw [hx,mulVec_smul] at hh
    apply smul_right_injective _ hq
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ hq]
    exact hh
  have hz (u : ProfileCol K) (hu : u ⬝ᵥ H.y = 0) :
      mixedSum F (d.toCoefficients.gamma (C u)) = 0 := by
    exact V.kill_mixed _ (by rw [he,hu,mul_zero,zero_div,zero_smul])
  obtain ⟨r,s,hR⟩ := V.trace_affine hη H E a b hs w
  have hM : mixedSum F (d.toCoefficients.gamma (C H.a)) = 0 :=
    mixed_extend _ _ _ r s hR (hz _ H.hsy) (hz _ (by rw [dotProduct_comm,A.across_y H hg]))
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp H.hY
  let z := k * (H.a ⬝ᵥ H.y) / q
  have hz0 : z ≠ 0 := div_ne_zero (mul_ne_zero hk (by rw [dotProduct_comm];exact H.ha)) hq
  refine ⟨(m/z) • C H.a,?_,?_⟩
  · rw [smul_mulVec,he,smul_smul,show (m/z)*(k*(H.a ⬝ᵥ H.y)/q) = m from div_mul_cancel₀ _ hz0,hm]
  · have hlin : mixedSum F (d.toCoefficients.gamma ((m/z) • C H.a)) =
        (m/z) • mixedSum F (d.toCoefficients.gamma (C H.a)) := by
      rw [map_smul,mixedSum,mixedSum,Finset.smul_sum]
      simp only [Pi.smul_apply,smul_smul,smul_eq_mul]
    rw [hlin,hM,smul_zero]

theorem second_readout [IsAlgClosed K] (hη : V.P η) :
    ∃ g, Jet.Second V.P c.first g ∧ ∀ t, V.P t →
      F.X t * sideForm A (d.U ξ *ᵥ η) t = V.δ t * g t := by
  obtain ⟨M,hm,h0⟩ := V.readout hη
  refine ⟨_,V.order_two (d.toCoefficients.gamma M),?_⟩
  intro t ht
  have hs : c.last ⬝ᵥ (d.U ξ *ᵥ η) = 0 := by
    have h : d.U ξ *ᵥ η ∈ (d.U ξ).mulVecLin.range := ⟨η,rfl⟩
    rw [A.plane] at h
    exact h
  have hh := V.traced M t ht
  rw [hm,h0,LinearMap.zero_apply,zero_add,across,sub_dotProduct,smul_dotProduct,hs,smul_zero,sub_zero] at hh
  rw [side_eval];exact hh

#print axioms readout
#print axioms second_readout
end Variation
end Plane
end Axes
end R21.Solo
