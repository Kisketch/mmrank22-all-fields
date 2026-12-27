import R21.TIdentify
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem alignment [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i j k : Fin 21) (hk : ∀ b : PhysicalAtom d, k ∈ b.support)
    (hs : SingleZero c i j k η) (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0) :
    ∃ t G l, Identifies d e t G l ∧ Aligned d c e i j k t l η := by
  obtain ⟨hset,hij,hik,hjk,u,J,a,y,h,f,hsI,h0,_,hiy,hvi,⟨r,hr,hW⟩,_,haj,_⟩ := hs
  have hkeep := hsI
  obtain ⟨core,b,_,_,_,hf,ht,ha,hy,hya,_,_,_,_,hE,hap,hbx,_,_,hli,_⟩ := hsI
  let D := d.rescale u
  let C := shifted c u
  let E := thirdShift e u
  have hkc : k ∈ c.support := by rw [hset];simp
  have he : k ∈ E.support := common e b c (hk b) hkc
  have haxis : AxisForm D η J a y := fun T hT => (hE T).mp hT
  have hi : i ∈ C.support := by rw [shifted_support,hset];simp
  have hj : j ∈ C.support := by rw [shifted_support,hset];simp
  have hc : k ∈ C.support := by rw [shifted_support,hset];simp
  have hiff (v : ProfileCol K) (m : Fin 21) :
      v ⬝ᵥ (D.U m *ᵥ η) = 0 ↔ v ⬝ᵥ (d.U m *ᵥ η) = 0 := by
    change v ⬝ᵥ (((↑((u m)⁻¹) : K) • d.U m) *ᵥ η) = 0 ↔ _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (Units.ne_zero _)
  have hiy' : D.U i *ᵥ η ∈ Submodule.span K {y} := by
    change ((↑((u i)⁻¹) : K) • d.U i) *ᵥ η ∈ _
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ hiy
  have hW' : ∃ q : K, q ≠ 0 ∧ D.W i = vecMulVec (q • (J.val *ᵥ a)) C.last := by
    refine ⟨(u i : K)*r,mul_ne_zero (Units.ne_zero _) hr,?_⟩
    change (u i : K) • d.W i = vecMulVec _ c.last
    rw [hW,← smul_smul,← smul_vecMulVec]
  have hg' := (w72_generic_rescale d u η).mpr hg
  have hsi' : C.last ⬝ᵥ (D.U i *ᵥ η) ≠ 0 := mt (hiff _ _).mp hsi
  obtain ⟨w,t,hw,hfree,htE,htk,_,hat,hnt,hnx,hvt⟩ :=
    live_geometry hn hg' core hf ht J a y ha hy haxis (b.rescale u) C E hbx hc he i hiy' hsi'
  let n := (D.U t *ᵥ η) ᵥ* (↑(J⁻¹) : Mat K)
  let v := (n ⬝ᵥ e.first)⁻¹ • (d.V t *ᵥ e.first)
  obtain ⟨l,_,hl,hcmp⟩ := read_single hn core hf ht J a y ha hy haxis (b.rescale u) C E
    hc he htE htk hat w hw hfree hli v hvt
  have hid := identify_row hn u e w hfree l t (n ⬝ᵥ e.first)⁻¹ (inv_ne_zero hnt) hcmp
  obtain ⟨hli',hlj,_,hjl⟩ := row_aligned hn hg' core hf ht J a y ha hy hya haxis (b.rescale u)
    C E hap hc he hi hj hik hjk hij hiy' hsi' hvi hW' w hw hfree l hid.1 hl
  change d.V t = vecMulVec v n at hvt
  refine ⟨t,_,l,hid,htE,htk,?_,(hiff _ _).mp hli',(hiff _ _).mp hlj,
    u,J,a,y,h,f,hkeep,h0,hjl,hiy,hvi,haj,(hiff _ _).mp hat,?_⟩
  · rw [hvt];exact rank_vecMulVec_le _ _
  · rw [hvt,vecMulVec_mulVec,op_smul_eq_smul,show n ⬝ᵥ (J.val *ᵥ a) = 0 from hnx,zero_smul]

#print axioms alignment
end R21.Pole
