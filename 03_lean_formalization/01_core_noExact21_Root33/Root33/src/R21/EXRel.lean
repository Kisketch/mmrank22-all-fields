import R21.EXBase
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Exceptional
variable (e : Exceptional d η)

noncomputable def first (y : Col K) : Word K :=
  e.slice.b * Frame.m d y e.a - e.slice.c * Frame.m d y e.b
noncomputable def second (y : Col K) : Word K :=
  e.slice.b * Frame.m d y e.b - e.slice.c * Frame.m d y e.c

theorem relations (y : Col K) : e.first y ∈ Rel d η ∧ e.second y ∈ Rel d η := by
  let b : D d η := ⟨e.slice.b,e.slice.hb.1⟩
  let c : D d η := ⟨e.slice.c,e.slice.hc.1⟩
  constructor
  · apply e.five.relation b c e.a e.b y
    change Frame.m d η e.a * e.slice.b = Frame.m d η e.b * e.slice.c
    rw [e.ma,e.mb,e.slice.rec₁]
  · apply e.five.relation b c e.b e.c y
    change Frame.m d η e.b * e.slice.b = Frame.m d η e.c * e.slice.c
    rw [e.mb,e.mc,e.slice.rec₂]

theorem read (u y : Col K) (j : Fin 21) : Frame.m d y u j = u ⬝ᵥ (d.U j *ᵥ y) :=
  d.toCoefficients.alpha_hyperplaneInput_apply y u j

theorem low_eq (j : Fin 21) (hj : Active e.H j) (y : Col K)
    (h1 : e.first y j = 0) (h2 : e.second y j = 0) :
    ∃ a : K, d.U j *ᵥ y = a • (d.U j *ᵥ η) := by
  obtain ⟨hb,hy,hz⟩ := e.slice.values j hj
  have hx := e.slice.nz e.five.dimM e.five.one j hj
  have hc := e.slice.full j hj
  simp only [first,second,Pi.sub_apply,Pi.mul_apply,read,hb] at h1 h2
  have hB : e.b ⬝ᵥ (d.U j *ᵥ y) = e.slice.param j * (e.a ⬝ᵥ (d.U j *ᵥ y)) := by
    apply mul_left_cancel₀ hc
    linear_combination -h1
  have hC : e.c ⬝ᵥ (d.U j *ᵥ y) = e.slice.param j * (e.b ⬝ᵥ (d.U j *ᵥ y)) := by
    apply mul_left_cancel₀ hc
    linear_combination -h2
  let a := (e.a ⬝ᵥ (d.U j *ᵥ y)) / e.slice.x j
  have ha : a * e.slice.x j = e.a ⬝ᵥ (d.U j *ᵥ y) := div_mul_cancel₀ _ hx
  refine ⟨a,sub_eq_zero.mp (e.separate _ ?_ ?_ ?_)⟩
  · rw [dotProduct_sub,dotProduct_smul,(e.reads j).1,smul_eq_mul,ha,sub_self]
  · rw [dotProduct_sub,dotProduct_smul,(e.reads j).2.1,smul_eq_mul,hy,hB,← ha];ring
  · rw [dotProduct_sub,dotProduct_smul,(e.reads j).2.2,smul_eq_mul,hz,hC,hB,← ha];ring

theorem simple (hg : MatrixColumnGeneric d.U η) (j : Fin 21) (hj : j ∈ G d η)
    (hz : ∀ y, e.first y j = 0 ∧ e.second y j = 0) : Low d η j := by
  by_cases ha : Active e.H j
  · choose a he using fun y => e.low_eq j ha y (hz y).1 (hz y).2
    refine ⟨fun l => a (Pi.single l 1),?_⟩
    ext b l
    have h := congrFun (he (Pi.single l 1)) b
    rw [mulVec_single_one,col_apply,Pi.smul_apply,smul_eq_mul,mul_comm] at h
    exact h.symm
  · exact e.point_pure hg j (e.has_point j hj ha)

theorem has_rel (hg : MatrixColumnGeneric d.U η) :
    ∃ k ∈ Rel d η, k ≠ 0 ∧ ∀ j, k j ≠ 0 → Active e.H j := by
  have hex : ∃ j ∈ G d η, ¬ Low d η j := by
    by_contra! hn
    exact e.bad hn
  obtain ⟨j,hj,hn⟩ := hex
  have hbad := mt (e.simple hg j hj) hn
  push Not at hbad
  obtain ⟨y,hy⟩ := hbad
  by_cases h : e.first y j = 0
  · refine ⟨e.second y,(e.relations y).2,fun he => hy h (congrFun he j),?_⟩
    intro i hi
    by_contra hh
    have h1 : e.slice.b i = 0 := by by_contra hb;exact hh ⟨_,e.slice.hb,hb⟩
    have h2 : e.slice.c i = 0 := by by_contra hc;exact hh ⟨_,e.slice.hc,hc⟩
    exact hi (by simp [second,h1,h2])
  · refine ⟨e.first y,(e.relations y).1,fun he => h (congrFun he j),?_⟩
    intro i hi
    by_contra hh
    have h1 : e.slice.b i = 0 := by by_contra hb;exact hh ⟨_,e.slice.hb,hb⟩
    have h2 : e.slice.c i = 0 := by by_contra hc;exact hh ⟨_,e.slice.hc,hc⟩
    exact hi (by simp [first,h1,h2])
end Exceptional
end R21.W
