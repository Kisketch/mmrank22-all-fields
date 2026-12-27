import R21.CPolarPlane

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {D E : Submodule K (Mat K)}
  {x y : Fin 3 → Fin 3 → K}

theorem slice_twice (E : Submodule K (Mat K)) : sliceSpace (sliceSpace E) = E := by
  have hsub : E ≤ sliceSpace (sliceSpace E) := by
    intro A ha
    apply (mem_sliceSpace _ A).mpr
    intro M hm
    rw [trace_mul_comm]
    exact (mem_sliceSpace E M).mp hm A ha
  have h1 := dim_sliceSpace E
  have h2 := dim_sliceSpace (sliceSpace E)
  exact (Submodule.eq_of_le_of_finrank_eq hsub (by omega)).symm

theorem Polar.outer {a b : Fin 3 → K} (h : Polar (sliceSpace E) a b) :
    vecMulVec a b ∈ E := by
  rw [← slice_twice E]
  apply (mem_sliceSpace _ _).mpr
  intro X hx
  rw [Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact h.2.2 X hx

theorem frame_mem {P Q : (Mat K)ˣ} {x y : Fin 3 → K} (h : vecMulVec x y ∈ E)
    (a b : K) :
    vecMulVec ((P : Mat K) *ᵥ (a • x)) ((Q : Mat K) *ᵥ (b • y)) ∈
      E.map (changeCoeff (trans_unit Q).unit P) := by
  have he : vecMulVec (a • x) (b • y) = (a*b) • vecMulVec x y := by
    ext i j
    simp [vecMulVec]
    ring
  have hh : vecMulVec (a • x) (b • y) ∈ E := he.symm ▸ E.smul_mem (a*b) h
  refine ⟨_,hh,?_⟩
  change (P : Mat K) * vecMulVec (a • x) (b • y) * (Q : Mat K)ᵀ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem PolarTriple.conic (h : PolarTriple (sliceSpace E) x y)
    (hx : ¬LinearIndependent K x) (hy : ¬LinearIndependent K y) : HasConic E := by
  obtain ⟨P,a,b,ha,hb,h0⟩ := plane_frame h.2.1 (fun i => (h.1 i).1) hx
  obtain ⟨Q,c,d,hc,hd,h1⟩ := plane_frame h.2.2.1 (fun i => (h.1 i).2.1) hy
  let H := E.map (changeCoeff (trans_unit Q).unit P)
  have e0 := frame_mem (P := P) (Q := Q) (h.1 1).outer a c
  have e1 := frame_mem (P := P) (Q := Q) (h.1 2).outer b d
  have e2 := frame_mem (P := P) (Q := Q) (h.1 0).outer 1 1
  rw [ha,hc] at e0
  rw [hb,hd] at e1
  rw [one_smul,one_smul,h0,h1] at e2
  have ha0 : (Matrix.single 0 0 1 : Mat K) ∈ H := by
    rw [Matrix.single_eq_single_vecMulVec_single]
    exact e0
  have ha1 : (Matrix.single 1 1 1 : Mat K) ∈ H := by
    rw [Matrix.single_eq_single_vecMulVec_single]
    exact e1
  have ha2 : (Matrix.single 0 1 1 + Matrix.single 1 0 1 : Mat K) ∈ H := by
    have e := H.sub_mem (H.sub_mem e2 ha0) ha1
    convert e using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec,Matrix.single_apply,Pi.single_apply]
  refine ⟨(trans_unit Q).unit,P,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ha0
  · exact ha1
  · exact ha2

def HasDepth (D : Submodule K (Mat K)) : Prop :=
  ∀ a b, Polar D a b → 2 ≤ finrank K (touch D a b)

theorem HasDepth.dual (h : HasDepth D) : HasDepth (transposeSpace D) := by
  intro a b hp
  have hh := hp.dual
  rw [trans_twice] at hh
  rw [touch_dual,trans_dim]
  exact h b a hh

theorem no_triple_few (hr : AllReads D) (ht : HasDepth D)
    (hn : ∀ a b, ¬PolarTriple D a b) : FewPoints D := by
  intro a b c ha hb hc
  by_contra! he
  let v : Fin 3 → Fin 3 → K := ![a,b,c]
  have hv (i : Fin 3) : Defect D (v i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have rev (r s : Fin 3 → K) (hr' : r ≠ 0) (hh : s ∉ K ∙ r) : r ∉ K ∙ s := by
    intro hm
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
    have h0 : z ≠ 0 := by intro he';rw [he',zero_smul] at hz;exact hr' hz.symm
    exact hh (Submodule.mem_span_singleton.mpr ⟨z⁻¹,by rw [← hz,inv_smul_smul₀ h0]⟩)
  have hs : Separate v := by
    intro i j hij
    have h1 := he.1
    have h2 := he.2.1
    have h3 := he.2.2
    have h4 := rev a b ha.1 h1
    have h5 := rev a c ha.1 h2
    have h6 := rev b c hb.1 h3
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢ <;> assumption
  choose w hw using fun i => (hv i).polar
  exact hn v w ⟨hw,hs,fun i j hij => (hw i).distinct (hw j) hr (hs i j hij),
    fun i => ht _ _ (hw i)⟩

theorem polar_close (hd : finrank K (sliceSpace E) = 5) (hr : AllReads (sliceSpace E))
    (hn : ¬WholeRow (sliceSpace E)) (hn' : ¬WholeRow (transposeSpace (sliceSpace E)))
    (hdeep : Deep (sliceSpace E)) (hcon : ¬HasConic E) :
    FewPoints (sliceSpace E) ∧ FewPoints (transposeSpace (sliceSpace E)) := by
  have ht : HasDepth (sliceSpace E) := fun _ _ ha => ha.touch_two hdeep
  have no (x y) (h : PolarTriple (sliceSpace E) x y) : False :=
    hcon (h.conic (h.dependent hd hn) (h.dual.dependent ((trans_dim _).trans hd) hn'))
  refine ⟨no_triple_few hr ht no, no_triple_few hr.dual ht.dual ?_⟩
  intro x y h
  have hh := h.dual
  rw [trans_twice] at hh
  exact no y x hh

end R21
