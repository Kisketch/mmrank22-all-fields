import R21.EXTriple
import R21.EXWeight
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Defect
variable (p : Defect d η)

noncomputable def ratio (i : Fin 21) : K := p.k i / p.slice.c i

theorem ratio_nz (i : Fin 21) (hi : i ∈ p.highSet) : p.ratio i ≠ 0 :=
  div_ne_zero hi (p.slice.full i (p.supp i hi))

noncomputable def invAt [IsAlgClosed K] (hg : General d η) (i : Fin 21) : Box K :=
  if hi : i ∈ p.highSet then p.ratio i • (p.units hg i hi).unit.inv else 0

theorem inv_act [IsAlgClosed K] (hg : General d η) (i : Fin 21) (hi : i ∈ p.highSet) :
    d.U i * p.invAt hg i = p.ratio i • (1 : Box K) := by
  rw [invAt,dif_pos hi,Matrix.mul_smul,show d.U i * (p.units hg i hi).unit.inv = 1 from
    (p.units hg i hi).unit.val_inv]

theorem interchange (w : Word K) (hw : w ∈ Rel d η) (j : Fin 21) (hj : j ∈ p.highSet)
    (i : Fin 21) : p.k j * w i = p.k i * w j := by
  have hz := p.five.rel_zero p.hk
    ((Rel d η).sub_mem ((Rel d η).smul_mem (p.k j) hw) ((Rel d η).smul_mem (w j) p.hk)) j hj
    (show p.k j * w j - w j * p.k j = 0 by ring)
  have hh : p.k j * w i - w j * p.k i = 0 := congrFun hz i
  rw [sub_eq_zero.mp hh,mul_comm]

theorem pull [IsAlgClosed K] (hg : General d η)
    (j : Fin 21) (hj : j ∈ p.highSet) (i : Fin 21) (y : Col K) :
    p.first (p.invAt hg j *ᵥ y) i =
      p.k i * (p.slice.param j * (p.a ⬝ᵥ y) - p.b ⬝ᵥ y) ∧
    p.second (p.invAt hg j *ᵥ y) i =
      p.k i * (p.slice.param j * (p.b ⬝ᵥ y) - p.c ⬝ᵥ y) := by
  obtain ⟨h1,h2⟩ := p.relations (p.invAt hg j *ᵥ y)
  have ha := p.interchange _ h1 j hj i
  have hb := p.interchange _ h2 j hj i
  have he : d.U j *ᵥ (p.invAt hg j *ᵥ y) = p.ratio j • y := by
    rw [mulVec_mulVec,p.inv_act hg j hj,smul_mulVec,one_mulVec]
  have hc : p.slice.c j * p.ratio j = p.k j := by
    rw [ratio,mul_div_cancel₀ _ (p.slice.full j (p.supp j hj))]
  have hbj := (p.slice.values j (p.supp j hj)).1
  constructor
  · apply mul_left_cancel₀ (show p.k j ≠ 0 from hj)
    rw [ha]
    conv_lhs =>
      rhs
      simp only [Exceptional.first,Pi.sub_apply,Pi.mul_apply,Exceptional.read,he,
        dotProduct_smul,smul_eq_mul,hbj]
    linear_combination p.k i * (p.slice.param j * (p.a ⬝ᵥ y) - p.b ⬝ᵥ y) * hc
  · apply mul_left_cancel₀ (show p.k j ≠ 0 from hj)
    rw [hb]
    conv_lhs =>
      rhs
      simp only [Exceptional.second,Pi.sub_apply,Pi.mul_apply,Exceptional.read,he,
        dotProduct_smul,smul_eq_mul,hbj]
    linear_combination p.k i * (p.slice.param j * (p.b ⬝ᵥ y) - p.c ⬝ᵥ y) * hc

theorem along [IsAlgClosed K] (hg : General d η) (i : Fin 21) (hi : i ∈ p.highSet)
    (y : Col K) (h1 : p.first y i = 0) (h2 : p.second y i = 0) : y ∈ K ∙ η := by
  obtain ⟨a,ha⟩ := p.low_eq i (p.supp i hi) y h1 h2
  exact Submodule.mem_span_singleton.mpr ⟨a,(Matrix.mulVec_injective_iff_isUnit.mpr
    (p.units hg i hi)) (by rw [mulVec_smul,ha])⟩

noncomputable def firstLin (i : Fin 21) : Col K →ₗ[K] K where
  toFun y := p.first y i
  map_add' := by intros; simp only [Exceptional.first,Pi.sub_apply,Pi.mul_apply,
    Exceptional.read,mulVec_add,dotProduct_add];ring
  map_smul' := by intros; simp only [Exceptional.first,Pi.sub_apply,Pi.mul_apply,
    Exceptional.read,mulVec_smul,dotProduct_smul,RingHom.id_apply,smul_eq_mul];ring

noncomputable def secondLin (i : Fin 21) : Col K →ₗ[K] K where
  toFun y := p.second y i
  map_add' := by intros; simp only [Exceptional.second,Pi.sub_apply,Pi.mul_apply,
    Exceptional.read,mulVec_add,dotProduct_add];ring
  map_smul' := by intros; simp only [Exceptional.second,Pi.sub_apply,Pi.mul_apply,
    Exceptional.read,mulVec_smul,dotProduct_smul,RingHom.id_apply,smul_eq_mul];ring

end Defect
end R21.W
