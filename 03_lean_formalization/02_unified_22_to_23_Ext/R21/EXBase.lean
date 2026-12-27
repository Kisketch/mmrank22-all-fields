import R21.WFrameEnd
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

def Low (d : Full K) (η : Col K) (j : Fin 21) : Prop :=
  ∃ r : Col K, vecMulVec (d.U j *ᵥ η) r = d.U j

namespace Exceptional
variable (e : Exceptional d η)

noncomputable abbrev H := cut (D d η) e.target
def I := {j | e.point j ≠ 0}

theorem has_point (j : Fin 21) (hj : j ∈ G d η) (ha : ¬ Active e.H j) : j ∈ e.I := by
  obtain ⟨v,hv,hjv⟩ := hj
  by_contra hn
  have hm : e.point j = 0 := by simpa [I] using hn
  apply ha
  let w := v - (v e.target / e.point e.target) • e.point
  have hw : w ∈ e.H := by
    refine ⟨(D d η).sub_mem hv ((D d η).smul_mem _ e.hp),?_⟩
    change v e.target - v e.target / e.point e.target * e.point e.target = 0
    rw [div_mul_cancel₀ _ e.nz,sub_self]
  exact ⟨w,hw,by simpa [w,hm] using hjv⟩

theorem point_pure (hg : MatrixColumnGeneric d.U η) (j : Fin 21) (hj : j ∈ e.I) :
    Low d η j := by
  obtain ⟨C,hC⟩ := conductor_le_of_one_mem d.toCoefficients.gamma.range (M d η) e.five.one e.hp
  have hw : IsPointWord (M d η) (d.toCoefficients.gamma C) := by rw [hC];exact e.word
  obtain ⟨p,s,_,hs,he,hu⟩ := d.pointWord_test_factors η e.five.good.1 e.five.one C hw
  have hp (l : Fin 21) (hl : l ∈ e.I) : d.U l *ᵥ η = p := hu l (by rw [hC];exact hl)
  have hd := d.span_eq_fixedColumnSpace_of_column_generic η e.five.good.1 hg e.I p s hs
    (by intro l hl;rw [← he,hC];by_contra hn;exact hl hn) hp
  unfold Low
  rw [hp j hj]
  have hm : d.U j ∈ fixedColumnSpace (Q := Fin 3) p := by
    rw [← hd];exact Submodule.subset_span ⟨j,hj,rfl⟩
  exact hm

noncomputable def a := Classical.choose (read_exists e.five.good.1 e.slice.hx)
noncomputable def b := Classical.choose (read_exists e.five.good.1 e.slice.hy)
noncomputable def c := Classical.choose (read_exists e.five.good.1 e.slice.hz)

theorem ma : Frame.m d η e.a = e.slice.x := Classical.choose_spec (read_exists e.five.good.1 e.slice.hx)
theorem mb : Frame.m d η e.b = e.slice.y := Classical.choose_spec (read_exists e.five.good.1 e.slice.hy)
theorem mc : Frame.m d η e.c = e.slice.z := Classical.choose_spec (read_exists e.five.good.1 e.slice.hz)

theorem abc : LinearIndependent K ![e.a,e.b,e.c] := by
  apply LinearIndependent.of_comp (Frame.m d η)
  have he : (Frame.m d η) ∘ ![e.a,e.b,e.c] = ![e.slice.x,e.slice.y,e.slice.z] := by
    funext i
    fin_cases i
    · exact e.ma
    · exact e.mb
    · exact e.mc
  rw [he]
  exact e.slice.basis₃

theorem separate (x : Col K)
    (ha : e.a ⬝ᵥ x = 0) (hb : e.b ⬝ᵥ x = 0) (hc : e.c ⬝ᵥ x = 0) : x = 0 := by
  let l := (dotProductBilin K K).flip x
  have hle : Submodule.span K (Set.range ![e.a,e.b,e.c]) ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have he : Submodule.span K (Set.range ![e.a,e.b,e.c]) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_span_eq_card e.abc,finrank_top];simp [Col])
  rw [he] at hle
  funext j
  have hz : Pi.single j 1 ⬝ᵥ x = 0 := hle (show Pi.single j 1 ∈ (⊤ : Submodule K (Col K)) from Submodule.mem_top)
  simpa using hz

theorem reads (j : Fin 21) :
    e.a ⬝ᵥ (d.U j *ᵥ η) = e.slice.x j ∧
    e.b ⬝ᵥ (d.U j *ᵥ η) = e.slice.y j ∧
    e.c ⬝ᵥ (d.U j *ᵥ η) = e.slice.z j :=
  ⟨(d.toCoefficients.alpha_hyperplaneInput_apply η e.a j).symm.trans (congrFun e.ma j),
   (d.toCoefficients.alpha_hyperplaneInput_apply η e.b j).symm.trans (congrFun e.mb j),
   (d.toCoefficients.alpha_hyperplaneInput_apply η e.c j).symm.trans (congrFun e.mc j)⟩

end Exceptional
end R21.W
