import R21.TReadsFields
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem upright (hn : η ≠ 0) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0) (h : AxisForm d η J a y)
    (w : firstD d η) (hfree : ∀ u, input d η u * w.val = 0 → u = 0)
    (l m : ProfileCol K) (hm : a ⬝ᵥ m = 0)
    (he : sliceMap d η w l = square J m) : l ⬝ᵥ y = 0 := by
  obtain ⟨k,hk,hh⟩ := on_x hn J a y ha hy h w hfree
  have hx := hh l
  rw [he,square,vecMulVec_mulVec,op_smul_eq_smul,← dotProduct_mulVec,
    mulVec_mulVec,Units.inv_mul,one_mulVec,dotProduct_comm m,hm,zero_smul] at hx
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hx.symm).resolve_right hy)).resolve_left hk

theorem zero_top_identified [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21)
    (u : Fin 21 → Kˣ) (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (hI : StableInput d η u J a y h f) (hiy : d.U ξ *ᵥ η ∈ Submodule.span K {y})
    (h0 : y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) = 0) :
    ∃ t G l, Identifies d e t G l ∧ l ⬝ᵥ (d.U ξ *ᵥ η) = 0 ∧
      ∃ m : ProfileCol K, c.last ⬝ᵥ m = 0 ∧ l ⬝ᵥ m ≠ 0 := by
  obtain ⟨core,b,z,_,_,hf,ht,ha,hy,hya,_,_,_,_,hE,_,hbx,_,_,hli,_⟩ := hI
  let D := d.rescale u
  let C := shifted c u
  let E := thirdShift e u
  obtain ⟨k,hc,he⟩ := adjacent C E
  have haxis : AxisForm D η J a y := fun T hT => (hE T).mp hT
  have hg' := (w72_generic_rescale d u η).mpr hg
  have hb := common (b.rescale u) C E hc he
  obtain ⟨w,hw,hfree⟩ := erase_common D η hn core hf ht (b.rescale u) k hb
  obtain ⟨t,htE,htk,hwt⟩ := live hn core hf ht J a y ha hy haxis (b.rescale u) E hbx k hb he w hw hfree
  have htop : sliceMap D η w a *ᵥ E.first = 0 := by
    obtain ⟨r,hr⟩ := block_top D η hn J a y hy haxis w
    have hh := congrArg (fun B : Mat K => B *ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first)) hr
    rw [← mulVec_mulVec,show J.val *ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) = e.first by
          rw [mulVec_mulVec,Units.mul_inv,one_mulVec],smul_mulVec,vecMulVec_mulVec,
          op_smul_eq_smul,h0,zero_smul,smul_zero] at hh
    exact hh
  have hat : a ⬝ᵥ (D.U t *ᵥ η) = 0 := by
    obtain ⟨r,hr⟩ := E.exists_basis
    have hW : D.W t = vecMulVec E.first (r ⟨t,htE⟩) := hr ⟨t,htE⟩
    have hh : D.toCoefficients.gamma (sliceMap D η w a) t = 0 := by
      change trace (D.W t * sliceMap D η w a) = 0
      rw [hW,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,htop,dotProduct_zero]
    rw [sliceMap,LinearMap.comp_apply,gamma_conductorMatrix,Pi.mul_apply,
      Coefficients.alpha_hyperplaneInput_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_right hwt
  obtain ⟨hnt,_,hvt⟩ := compress_at hn hg' core hf ht J a y ha hy haxis E htE hat
  let n := (D.U t *ᵥ η) ᵥ* (↑(J⁻¹) : Mat K)
  let v := (n ⬝ᵥ e.first)⁻¹ • (d.V t *ᵥ e.first)
  obtain ⟨l,hsq,hl,hcmp⟩ := read_single hn core hf ht J a y ha hy haxis (b.rescale u) C E
    hc he htE htk hat w hw hfree hli v hvt
  have hid := identify_row hn u e w hfree l t (n ⬝ᵥ e.first)⁻¹ (inv_ne_zero hnt) hcmp
  have hm := (erase_square hn core hf ht J a y ha hy haxis (b.rescale u) C E
    hc he htE htk hat w hw hfree).1
  have hlm : l ⬝ᵥ (D.U t *ᵥ η) ≠ 0 := by
    have hlv := (read_unique hn w hfree l v t hcmp).1
    obtain ⟨m,_,hmt⟩ := next_row (d := D.rotate) E t htE
    change D.U t = vecMulVec m E.last at hmt
    rw [hmt,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at hlv ⊢
    apply mul_ne_zero _ (right_ne_zero_of_mul hlv)
    intro hz
    have h1 := core.one_mem
    rw [hf] at h1
    obtain ⟨r,hrr⟩ := D.exists_normalizing_row η hn h1
    have h0 := hrr t
    rw [hmt,vecMulVec_mulVec,op_smul_eq_smul,hz,zero_smul,dotProduct_zero] at h0
    exact zero_ne_one h0
  refine ⟨t,_,l,hid,?_,D.U t *ᵥ η,hm,hlm⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hiy
  rw [← hr,dotProduct_smul,upright hn J a y ha hy haxis w hfree l _ hat hsq,smul_zero]

#print axioms upright
#print axioms zero_top_identified
end R21.Pole
