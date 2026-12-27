import R21.TSameSlot
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem pivot_identified [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i : Fin 21) (hi : i ∈ c.support)
    (hs : PivotAt d c i false η) (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0) :
    ∃ t G l, Identifies d e t G l ∧ l ⬝ᵥ (d.U i *ᵥ η) = 0 ∧
      (l ⬝ᵥ (d.U i *ᵥ c.first) = 0 → d.U i *ᵥ η ∈ Submodule.span K {d.U i *ᵥ c.first}) := by
  obtain ⟨u,J,a,y,h,f,hI,_,hiy,hp⟩ := hs
  simp only [Bool.false_eq_true,if_false] at hp
  obtain ⟨core,b,z,_,_,hf,ht,ha,hy,hya,_,hpair,_,_,hE,hap,hbx,_,_,hli,_⟩ := hI
  let D := d.rescale u
  let C := shifted c u
  let E := thirdShift e u
  obtain ⟨k,hc,he⟩ := adjacent C E
  have haxis : AxisForm D η J a y := fun T hT => (hE T).mp hT
  have hi' : i ∈ C.support := by rw [shifted_support];exact hi
  have hiff (v ξ : ProfileCol K) : v ⬝ᵥ (D.U i *ᵥ ξ) = 0 ↔ v ⬝ᵥ (d.U i *ᵥ ξ) = 0 := by
    change v ⬝ᵥ (((↑((u i)⁻¹) : K) • d.U i) *ᵥ ξ) = 0 ↔ _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (Units.ne_zero _)
  have hiy' : D.U i *ᵥ η ∈ Submodule.span K {y} := by
    change ((↑((u i)⁻¹) : K) • d.U i) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ hiy
  have hg' := (w72_generic_rescale d u η).mpr hg
  have hsi' : C.last ⬝ᵥ (D.U i *ᵥ η) ≠ 0 := mt (hiff _ _).mp hsi
  obtain ⟨w,t,hw,hfree,htE,htk,_,hat,hnt,_,hvt⟩ :=
    live_geometry hn hg' core hf ht J a y ha hy haxis (b.rescale u) C E hbx hc he i hiy' hsi'
  let n := (D.U t *ᵥ η) ᵥ* (↑(J⁻¹) : Mat K)
  let v := (n ⬝ᵥ e.first)⁻¹ • (d.V t *ᵥ e.first)
  obtain ⟨l,_,hl,hcmp⟩ := read_single hn core hf ht J a y ha hy haxis (b.rescale u) C E
    hc he htE htk hat w hw hfree hli v hvt
  have hid := identify_row hn u e w hfree l t (n ⬝ᵥ e.first)⁻¹ (inv_ne_zero hnt) hcmp
  have hkill := same_slot hn ht J a y h f z.val ha hy hya haxis hpair (b.rescale u) C hap hp hi' hiy'
  have htop := top_column hn w J a y hy haxis i hiy' (fun eq => hsi' (by rw [eq,dotProduct_zero]))
  obtain ⟨_,hr,hG,_⟩ := fixed_axis hn w hfree a ha C i hi' htop hkill hli hsi'
  have hwi : w.val i ≠ 0 := by
    intro hz
    exact ha (free_all_columns D η hn w hfree C.first C.first_ne_zero a
      (fun j hj => hG j ⟨hj,fun h => hj (h.symm ▸ hz)⟩))
  have hli' := row_vanish C w l hl hi' hwi
  refine ⟨t,_,l,hid,(hiff _ _).mp hli',?_⟩
  intro hlp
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
  have hsp : C.last ⬝ᵥ (D.U i *ᵥ C.first) ≠ 0 := by
    change D.toCoefficients.alpha (hyperplaneInput C.first C.last).val i ≠ 0 at hi'
    rwa [Coefficients.alpha_hyperplaneInput_apply] at hi'
  have hm' := row_intersection C.last a l b.first _ _ _ ha
    ((b.inter_nonempty_iff c).mp (adjacent b c)) hap hm hat hlm hli' ((hiff _ _).mpr hlp) hsp hr
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hm'
  change q • (((↑((u i)⁻¹) : K) • d.U i) *ᵥ c.first) = ((↑((u i)⁻¹) : K) • d.U i) *ᵥ η at hq
  rw [smul_mulVec,smul_mulVec,smul_comm] at hq
  exact Submodule.mem_span_singleton.mpr ⟨q,(smul_right_injective _ (Units.ne_zero _)) hq⟩

#print axioms pivot_identified
end R21.Pole
