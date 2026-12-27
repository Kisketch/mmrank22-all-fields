import R21.TSpare
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem zero_read (hn : η ≠ 0) (hg : W72Generic d η)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (J : (Mat K)ˣ) (a y : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0) (h : AxisForm d η J a y)
    (i : Fin 21) (hi : a ⬝ᵥ (d.U i *ᵥ η) = 0) :
    ∀ l, l ⬝ᵥ (d.U i *ᵥ η) = 0 → d.V i *ᵥ (J.val *ᵥ l) = 0 := by
  let p := d.U i *ᵥ η
  have h1 := c.one_mem
  rw [hf] at h1
  obtain ⟨m,hm⟩ := d.exists_normalizing_row η hn h1
  have he : (profile d η).2.1 = 4 := by rw [ht]
  obtain ⟨x,z,hl,hx,hz⟩ := axis_band d η J a y hy h
  have hv := vanish_of_band d η hn c hf he a x z ha hl hx hz i hi
  have hr (l : ProfileCol K) (hl : l ⬝ᵥ p = 0) :
      d.V i *ᵥ (J.val *ᵥ l) ∈ Submodule.span K {η} := by
    have hq := hv _ (alt_mem d η J (fun C hC => (h C hC).1) l m)
    change d.V i *ᵥ ((J.val * (vecMulVec l m - vecMulVec m l)) *ᵥ p) ∈ _ at hq
    rwa [← mulVec_mulVec,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,show m ⬝ᵥ p = 1 from hm i,hl,one_smul,zero_smul,sub_zero] at hq
  intro l h0
  have hh := axis_compress_read d η hg i J p m (hm i) hr (J.val *ᵥ l)
  have heq : (↑(J⁻¹) : Mat K) *ᵥ (J.val *ᵥ l) = l := by rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  rw [heq,show l ⬝ᵥ p = 0 from h0,zero_smul] at hh
  exact hh

def Pinned (d : Alg21 K) (c : PhysicalAtom d.rotate) (i k : Fin 21)
    (r : ProfileCol K) (t : ProfileCol K) : Prop :=
  ∃ (u : Fin 21 → Kˣ) (J : (Mat K)ˣ) (a y h f : ProfileCol K) (z : Fin 21 → K),
    PairEq (d.rescale u) t J a y h f z ∧
    h ⬝ᵥ c.first = 0 ∧ (∃ q : K, q ≠ 0 ∧ a = q • r) ∧
    d.U i *ᵥ t ≠ 0 ∧ d.U i *ᵥ t ∈ Submodule.span K {y} ∧
    (∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0) ∧
    (∀ b, b ⬝ᵥ (d.U i *ᵥ t) = 0 → d.V i *ᵥ (J.val *ᵥ b) = 0) ∧
    (∀ b, b ⬝ᵥ (d.U k *ᵥ c.first) = 0 → d.V k *ᵥ (J.val *ᵥ b) = 0) ∧
    r ⬝ᵥ (d.U i *ᵥ t) ≠ 0 ∧
    (c.last ⬝ᵥ (d.U i *ᵥ t)) * (r ⬝ᵥ (d.U i *ᵥ c.first)) =
      (r ⬝ᵥ (d.U i *ᵥ t)) * (c.last ⬝ᵥ (d.U i *ᵥ c.first))

theorem pinned_to_double (c : PhysicalAtom d.rotate) (i k : Fin 21) (l r g e : ProfileCol K)
    (hl : l ⬝ᵥ (d.U k *ᵥ c.first) = 0) (hr : r ⬝ᵥ (d.U k *ᵥ c.first) = 0)
    (hi : LinearIndependent K ![r,l])
    (hg : ∀ v, (∀ j ∈ c.support, j ≠ i → d.V j *ᵥ v = 0) → g ⬝ᵥ v = 0)
    (he : ∀ v, d.V i *ᵥ v = 0 → d.V k *ᵥ v = 0 → v = (g ⬝ᵥ v) • e)
    (t : ProfileCol K) (ht : Pinned d c i k r t) :
    DoubleRead d c.first l r g e (readForm (d.U i) r) (readForm (d.U i) l) t := by
  obtain ⟨u,J,a,y,h,f,z,hp,h0,⟨q,hq,hqr⟩,hne,hy,hj,hvi,hvk,hA,_⟩ := ht
  let A := r ⬝ᵥ (d.U i *ᵥ t)
  let B := l ⬝ᵥ (d.U i *ᵥ t)
  let b := A • l - B • r
  have hb : b ⬝ᵥ (d.U i *ᵥ t) = 0 := by
    unfold b
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm A B)
  have hyb : y ⬝ᵥ b = 0 := by
    obtain ⟨w,hw⟩ := Submodule.mem_span_singleton.mp hy
    have hw0 : w ≠ 0 := by intro hz; rw [hz,zero_smul] at hw;exact hne hw.symm
    rw [← hw,dotProduct_smul,smul_eq_mul] at hb
    rw [dotProduct_comm];exact (mul_eq_zero.mp hb).resolve_left hw0
  have hx := hg _ hj
  have hgr : g ⬝ᵥ (J.val *ᵥ r) = 0 := by
    rw [hqr,mulVec_smul,dotProduct_smul,smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left hq
  have hkb : b ⬝ᵥ (d.U k *ᵥ c.first) = 0 := by
    unfold b
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,hl,hr,smul_zero,smul_zero,sub_zero]
  have hrep := he _ (hvi b hb) (hvk b hkb)
  have hval : g ⬝ᵥ (J.val *ᵥ b) = A * (g ⬝ᵥ (J.val *ᵥ l)) := by
    unfold b
    rw [mulVec_sub,mulVec_smul,mulVec_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      hgr,smul_zero,sub_zero,smul_eq_mul]
  rw [hval] at hrep
  refine ⟨u,J,a,y,h,f,z,hp,h0,hyb,hx,hrep,?_⟩
  intro hz
  change A * (g ⬝ᵥ (J.val *ᵥ l)) = 0 at hz
  rw [hz,zero_smul] at hrep
  have hb0 : b = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit)
    (hrep.trans (mulVec_zero _).symm)
  have hsum : (-B) • r + A • l = 0 := by rw [neg_smul,add_comm,← sub_eq_add_neg];exact hb0
  exact hA (LinearIndependent.pair_iff.mp hi _ _ hsum).2

#print axioms zero_read
#print axioms pinned_to_double
end R21.Pole
