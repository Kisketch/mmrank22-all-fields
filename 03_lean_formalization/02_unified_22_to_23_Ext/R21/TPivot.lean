import R21.TDense
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Route
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

def PivotAt (d : Alg21 K) (r : PhysicalAtom d.rotate)
    (i : Fin 21) (zero : Bool) (η : ProfileCol K) : Prop :=
  ∃ u J a y h f, StableInput d η u J a y h f ∧
    d.U i *ᵥ η ≠ 0 ∧ d.U i *ᵥ η ∈ Submodule.span K {y} ∧
    (if zero then
      h ⬝ᵥ r.first = 0 ∧ i ∈ r.support ∧ d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧
      (∃ k : K, k ≠ 0 ∧ d.W i = vecMulVec (k • (J.val *ᵥ a)) r.last) ∧
      (∀ j ∈ r.support, d.V j *ᵥ (J.val *ᵥ a) ≠ 0 → j = i)
    else h ⬝ᵥ r.first ≠ 0)

theorem pivot_exists [IsAlgClosed K] (r : PhysicalAtom d.rotate)
    (hn : η ≠ 0) (hg : W72Generic d η) (hchart : Chart d η) :
    ∃ j : Fin 21 × Bool, PivotAt d r j.1 j.2 η := by
  obtain ⟨u,c,J,a,y,b,hf,ht,ha,hy,hs,hj,hr,he,hap,hbx,h1,h2,h3,h4⟩ := hchart
  obtain ⟨h,f,z,A,B,hz,hp,hB,hread⟩ := two_columns _ η hn c hf ht J a y ha hy hj hr
  have heq := exact_space _ η ht J a y ha hy he
  have hsingle := fun r => single_original η hn hg u ht J a y h f z.val ha hy hs he hp b r hap hbx
  have hkeep : StableInput d η u J a y h f :=
    ⟨c,b,z,A,B,hf,ht,ha,hy,hs,hz,hp,hB,hread,heq,hap,hbx,h1,h2,h3,h4,
      perp_eq hn c hf ht J a y ha hy hs he,hsingle⟩
  have hnorm := c.one_mem
  rw [hf] at hnorm
  obtain ⟨l,hl⟩ := (d.rescale u).exists_normalizing_row η hn hnorm
  have hne (i) : d.U i *ᵥ η ≠ 0 := by
    intro hi
    have hh := hl i
    change l ⬝ᵥ (((↑((u i)⁻¹) : K) • d.U i) *ᵥ η) = 1 at hh
    rw [smul_mulVec,hi,smul_zero,dotProduct_zero] at hh
    exact zero_ne_one hh
  by_cases h0 : h ⬝ᵥ r.first = 0
  · obtain ⟨i,hi,_,hv,hiy,hw,hu⟩ := hsingle r h0
    exact ⟨(i,true),u,J,a,y,h,f,hkeep,hne i,hiy,h0,hi,hv,hw,hu⟩
  obtain ⟨i,hi⟩ := y_label _ η hn c hf ht J a y ha hy hj hr
  have hh := (Submodule.span K {y}).smul_mem (u i : K) hi
  change (u i : K) • (((↑((u i)⁻¹) : K) • d.U i) *ᵥ η) ∈ _ at hh
  rw [smul_mulVec,smul_smul,Units.mul_inv,one_smul] at hh
  exact ⟨(i,false),u,J,a,y,h,f,hkeep,hne i,hh,h0⟩

theorem dense_pivot [IsAlgClosed K] (r : PhysicalAtom d.rotate)
    (p : MvPolynomial (Fin 3) K) (hp : p ≠ 0)
    (hall : ∀ η, OpenAt p η → η ≠ 0 ∧ W72Generic d η ∧ Chart d η) :
    ∃ (i : Fin 21) (zero : Bool), Dense (fun η => OpenAt p η ∧ PivotAt d r i zero η) := by
  let F := fun j : Fin 21 × Bool => fun η => OpenAt p η ∧ PivotAt d r j.1 j.2 η
  have h : Dense (fun η => ∃ j, F j η) := by
    intro q hq
    obtain ⟨η,hη⟩ : ∃ η, MvPolynomial.eval η (q*p) ≠ 0 := by
      by_contra! h0
      exact mul_ne_zero hq hp (MvPolynomial.funext (by simpa using h0))
    rw [map_mul] at hη
    have hηp := right_ne_zero_of_mul hη
    obtain ⟨hn,hg,hc⟩ := hall η hηp
    obtain ⟨j,hj⟩ := pivot_exists r hn hg hc
    exact ⟨η,left_ne_zero_of_mul hη,j,hηp,hj⟩
  obtain ⟨⟨i,t⟩,hi⟩ := dense_finite (P := F) h
  exact ⟨i,t,hi⟩

theorem fixed_or_moving (U : Mat K) (P : ProfileCol K → Prop) (hd : Dense P) :
    (∃ x : ProfileCol K, x ≠ 0 ∧ ∀ t, U *ᵥ t ∈ Submodule.span K {x}) ∨
    (2 ≤ U.rank ∧ ∀ x : ProfileCol K, x ≠ 0 →
      Dense (fun η => P η ∧ U *ᵥ η ∉ Submodule.span K {x})) := by
  by_cases hr : U.rank ≤ 1
  · left
    obtain ⟨x,y,hxy⟩ := exists_vecMulVec_of_rank_le_one U hr
    by_cases hx : x = 0
    · refine ⟨1,one_ne_zero,fun t => ?_⟩
      rw [← hxy,hx,zero_vecMulVec,zero_mulVec];exact Submodule.zero_mem _
    refine ⟨x,hx,fun t => ?_⟩
    rw [← hxy,vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine Or.inr ⟨by omega,?_⟩
  intro x hx q hq
  obtain ⟨g,hg,hgood⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => U)
    (fun _ : Unit => Submodule.span K {x})
  obtain ⟨η,hη,hh⟩ := hd (q*g) (mul_ne_zero hq hg)
  unfold OpenAt at hη
  rw [map_mul] at hη
  refine ⟨η,left_ne_zero_of_mul hη,hh,?_⟩
  intro h
  have hle : U.mulVecLin.range ≤ Submodule.span K {x} := by
    rintro _ ⟨t,rfl⟩
    exact hgood η (right_ne_zero_of_mul hη) () () h t
  have hlt := Submodule.finrank_mono hle
  rw [Matrix.finrank_range_mulVecLin,finrank_span_singleton hx] at hlt
  exact hr hlt

#print axioms pivot_exists
#print axioms dense_pivot
#print axioms fixed_or_moving
end R21.Joint
