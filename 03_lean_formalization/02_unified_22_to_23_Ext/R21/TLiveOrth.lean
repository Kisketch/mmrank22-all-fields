import R21.TEraseCommon
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem common_zero (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    {k : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (C : Mat K) (hz : d.toCoefficients.gamma C k = 0) :
    c.last ⬝ᵥ (C *ᵥ e.first) = 0 := by
  obtain ⟨n,hn⟩ := e.exists_basis
  let l : e.support := ⟨k,he⟩
  have hW : d.W k = vecMulVec e.first (n l) := hn l
  obtain ⟨m,hm,hW'⟩ := next_row c k hk
  obtain ⟨r,hr⟩ : ∃ r, e.first r ≠ 0 := by simpa [funext_iff] using e.first_ne_zero
  have hrow : e.first r • n l = m r • c.last := congrArg (fun D : Mat K => D r) (hW.symm.trans hW')
  have hmr : m r ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hrow
    exact smul_ne_zero hr (n.ne_zero l) hrow
  change trace (d.W k * C) = 0 at hz
  rw [hW,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec] at hz
  have hh := congrArg (fun z => z ⬝ᵥ (C *ᵥ e.first)) hrow
  rw [smul_dotProduct,smul_dotProduct,hz,smul_zero,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hmr

theorem live_orthogonal (hn : η ≠ 0) (J : (Mat K)ˣ) (a y : ProfileCol K) (hy : y ≠ 0)
    (h : AxisForm d η J a y) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    {k : Fin 21} (hk : k ∈ c.support) (he : k ∈ e.support)
    (w : firstD d η) (hw : w.val k = 0) (i : Fin 21)
    (hiy : d.U i *ᵥ η ∈ Submodule.span K {y})
    (hsi : c.last ⬝ᵥ (d.U i *ᵥ η) ≠ 0) :
    let C := fun l => d.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η l)
    C a *ᵥ e.first = 0 ∧
    (∀ l, c.last ⬝ᵥ (C l *ᵥ e.first) = 0 ∧ a ⬝ᵥ (C l *ᵥ e.first) = 0) ∧
    ∀ j ∈ e.support, w.val j ≠ 0 → a ⬝ᵥ (d.U j *ᵥ η) = 0 := by
  intro C
  have hs (l) : c.last ⬝ᵥ (C l *ᵥ e.first) = 0 := by
    apply common_zero c e hk he
    unfold C
    rw [gamma_conductorMatrix,Pi.mul_apply,hw,mul_zero]
  have hh : C a *ᵥ e.first = 0 := by
    obtain ⟨n,hn'⟩ := top_column hn w J a y hy h i hiy
      (fun h0 => hsi (by rw [h0,dotProduct_zero]))
    change vecMulVec (d.U i *ᵥ η) n = C a at hn'
    have hz := hs a
    rw [← hn',vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at hz
    rw [← hn',vecMulVec_mulVec,op_smul_eq_smul,(mul_eq_zero.mp hz).resolve_right hsi,zero_smul]
  refine ⟨hh,fun l => ⟨hs l,?_⟩,?_⟩
  · have hr : l ᵥ* C a = a ᵥ* C l := d.conductorMatrix_hyperplane_reciprocity η hn w a l
    rw [dotProduct_mulVec,← hr,← dotProduct_mulVec,hh,dotProduct_zero]
  intro j hj hwj
  obtain ⟨v,hv⟩ := e.exists_basis
  have hW : d.W j = vecMulVec e.first (v ⟨j,hj⟩) := hv ⟨j,hj⟩
  have hz : d.toCoefficients.gamma (C a) j = 0 := by
    change trace (d.W j * C a) = 0
    rw [hW,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,← dotProduct_mulVec,hh,dotProduct_zero]
  unfold C at hz
  rw [gamma_conductorMatrix,Pi.mul_apply,Coefficients.alpha_hyperplaneInput_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_right hwj

#print axioms common_zero
#print axioms live_orthogonal
end R21.Pole
