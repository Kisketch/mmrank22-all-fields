import R21.TColumnData
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def PoleAt (d : Alg21 K) (η p x T l : ProfileCol K) (Y : Mat K) (r : Fin 21) : Prop :=
  Scaled d η p x T l Y ∧ d.V r *ᵥ x ≠ 0 ∧
  ∃ (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K),
    PairEq d η J a y h f ζ ∧ y ⬝ᵥ a ≠ 0 ∧ h ⬝ᵥ p = 0 ∧ f ⬝ᵥ p ≠ 0 ∧
    (∃ q : K, q ≠ 0 ∧ x = q • (J.val *ᵥ a)) ∧
    (∃ q : K, q ≠ 0 ∧ J.val *ᵥ l = q • T) ∧
    (∃ q : K, q ≠ 0 ∧ Y *ᵥ η = q • y) ∧
    a ⬝ᵥ (d.U r *ᵥ η) ≠ 0 ∧
    ColumnData d η x T l J a y h f ∧ TwoRows d η (J.val *ᵥ a) y h f (y ⬝ᵥ a)

theorem to_pole (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i j k t : Fin 21) (hk : ∀ b : PhysicalAtom d, k ∈ b.support)
    (hs : SingleZero c i j k η) (l : ProfileCol K) (hl : l ≠ 0)
    (ha' : Aligned d c e i j k t l η)
    (x θ : ProfileCol K) (hw : d.W i = vecMulVec x c.last)
    (hθ : ∀ h : ProfileCol K, h ≠ 0 → η ⬝ᵥ h = 0 → h ⬝ᵥ c.first = 0 →
      ∀ i ∉ c.support, h ⬝ᵥ (d.V i *ᵥ θ) ≠ 0) :
    ∃ r ∈ e.support, r ≠ k ∧ r ≠ t ∧ PoleAt d η c.first x e.first l (d.U i) r := by
  obtain ⟨hset,hij,hik,hjk,_⟩ := hs
  obtain ⟨_,_,_,hli,_,u,J,a,y,h,f,hI,h0,hT,hiy,hvi,haj,hat,_⟩ := ha'
  have hi : i ∈ c.support := by rw [hset];simp
  obtain ⟨q,hq,hx,hkill⟩ := pinned_input c i hi x hw u J a y h f hI h0 hvi
  obtain ⟨core,b,z,A,B,hf,_,ha,hy,hya,_,hp,hB0,ho,_,hap,_⟩ := hI
  let D := d.rescale u
  let C := shifted c u
  let E := thirdShift e u
  have hc : k ∈ c.support := by rw [hset];simp
  have he : k ∈ E.support := common e b c (hk b) hc
  have hc' : k ∈ C.support := by rw [shifted_support];exact hc
  have hj : j ∈ c.support := by rw [hset];simp
  have hj' : j ∈ C.support := by rw [shifted_support];exact hj
  have hiff (m : Fin 21) : a ⬝ᵥ (D.U m *ᵥ η) = 0 ↔ a ⬝ᵥ (d.U m *ᵥ η) = 0 := by
    change a ⬝ᵥ (((↑((u m)⁻¹) : K) • d.U m) *ᵥ η) = 0 ↔ _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_eq_zero]
    exact or_iff_right (Units.ne_zero _)
  have hθ' : ∀ i ∉ C.support, h ⬝ᵥ (D.V i *ᵥ θ) ≠ 0 := by
    rw [shifted_support]
    exact hθ h (hp.2.2.1.ne_zero 0) hp.1 h0
  obtain ⟨r,hr,hrk,hrt,har,hvr⟩ := off_label hn core hf (b.rescale u) C E J a y h f z.val
    ha hap hp θ hθ' hc' he ((hiff t).mpr hat)
  have hp' := pair_raw d η u J a y h f z.val hp
  have hfp := reading_nonzero hn hg c J a y h f _ hp' h0 i hi hvi
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨v,hv⟩ := D.exists_normalizing_row η hn h1
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp hiy
  have hm0 : m ≠ 0 := by
    intro hz
    have hh := hv i
    change v ⬝ᵥ (((↑((u i)⁻¹) : K) • d.U i) *ᵥ η) = 1 at hh
    rw [smul_mulVec,← hm,hz,zero_smul,smul_zero,dotProduct_zero] at hh
    exact zero_ne_one hh
  have hyl : y ⬝ᵥ l = 0 := by
    rw [← hm,dotProduct_smul,smul_eq_mul] at hli
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp hli).resolve_left hm0
  have hB := second_image hn ((w72_generic_rescale d u η).mpr hg) C E J a y h f l hya hl
    hyl hT hc' he hj' hjk (mt (hiff j).mp haj) (hkill j hj hij.symm) z.val hp h0 A B ho
  have hrw := two_rows hn core hf J a y h f l ha hy z.val hp A B ho hl hyl hB
  refine ⟨r,hr,hrk,hrt,scale_pair J a y h f _ hp' _ _ _ l _ h0 hfp hn ⟨q,hq,hx⟩ hT
    ⟨m,hm0,hm.symm⟩,?_,J,a,y,h,f,_,hp',hya,h0,hfp,⟨q,hq,hx⟩,hT,
    ⟨m,hm0,hm.symm⟩,mt (hiff r).mpr har,column_data u x e.first l J a y h f A B hB0 ho hB
      ⟨q,hq,hx⟩ hT,rows_raw u _ _ _ _ _ hrw⟩
  rw [hx,mulVec_smul]
  exact smul_ne_zero hq hvr

#print axioms to_pole
end R21.Pole
