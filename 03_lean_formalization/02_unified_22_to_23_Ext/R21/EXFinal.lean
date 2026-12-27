import R21.EXAffine
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} [IsAlgClosed K]
namespace Defect
variable (p : Defect d η)
include p

theorem impossible (hg : General d η) (hs : Safe d η) : False := by
  obtain ⟨A,B,h⟩ := p.affine hg hs
  let μ := fun i => (p.invAt hg i).det / p.ratio i
  apply p.quadratic A.adjugate ((A+B).adjugate - A.adjugate - B.adjugate) B.adjugate μ
  · intro i hi
    have hd := congrArg Matrix.det (p.inv_act hg i hi)
    rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at hd
    have hh : (d.U i).det * (p.invAt hg i).det ≠ 0 := by
      rw [hd];exact pow_ne_zero _ (p.ratio_nz i hi)
    exact div_ne_zero (mul_ne_zero_iff.mp hh).2 (p.ratio_nz i hi)
  · intro i hi
    rw [← adj_expand,← h i hi]
    have he := congrArg (fun M : Box K => M * (p.invAt hg i).adjugate) (p.inv_act hg i hi)
    change d.U i * p.invAt hg i * (p.invAt hg i).adjugate =
      (p.ratio i • (1 : Box K)) * (p.invAt hg i).adjugate at he
    rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.one_mul] at he
    unfold μ
    rw [div_eq_inv_mul,← smul_smul,he,inv_smul_smul₀ (p.ratio_nz i hi)]
end Defect

theorem no_exceptional (hc : MatrixColumnGeneric d.U η) (hg : General d η)
    (hs : Safe d η) : ¬ Nonempty (Exceptional d η) := by
  rintro ⟨e⟩
  obtain ⟨k,hk,hn,hj⟩ := e.has_rel hc
  let p : Defect d η := ⟨e,hc,k,hk,hn,hj⟩
  exact p.impossible hg hs

theorem genericExclusion (d : Full K) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ η, MvPolynomial.eval η q ≠ 0 →
      ∀ u : Fin 21 → Kˣ, ¬ Nonempty (Exceptional (d.rescale u) η) := by
  obtain ⟨q,hq,h⟩ := ready_open d
  refine ⟨q,hq,?_⟩
  intro η hη u
  obtain ⟨hc,hg,hs⟩ := h η hη u
  exact no_exceptional hc hg hs

end R21.W
