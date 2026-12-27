import R21.TFree
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

noncomputable def columnGroup (d : Alg21 K) (t : Set (Fin 21) × Fin 21) :
    Submodule K (ProfileCol K) :=
  ⨆ i : t.1, (d.U i.val * d.V t.2).mulVecLin.range

def ColGeneral (d : Alg21 K) (η : ProfileCol K) : Prop :=
  MatrixSubspaceGeneric d.U (columnGroup d) η

theorem col_open (d : Alg21 K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, MvPolynomial.eval η p ≠ 0 → ColGeneral d η :=
  polynomial_open_matrixSubspaceGeneric _ _

theorem group_units (d : Alg21 K) (u : Fin 21 → Kˣ) (t : Set (Fin 21) × Fin 21) :
    columnGroup (d.rescale u) t = columnGroup d t := by
  unfold columnGroup
  apply iSup_congr
  intro i
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨(↑((u i.val)⁻¹) : K) • w,?_⟩
    simp only [mulVecLin_apply,ExactAlgorithm.rescale,Coefficients.rescale,Units.smul_def,
      Matrix.smul_mul,smul_mulVec,mulVec_smul]
  · rintro ⟨w,rfl⟩
    refine ⟨(u i.val : K) • w,?_⟩
    simp only [mulVecLin_apply,ExactAlgorithm.rescale,Coefficients.rescale,Units.smul_def,
      Matrix.smul_mul,smul_mulVec,mulVec_smul,smul_smul,Units.mul_inv,Units.inv_mul,one_smul]

theorem col_units (d : Alg21 K) (η : ProfileCol K) (hg : ColGeneral d η)
    (u : Fin 21 → Kˣ) : ColGeneral (d.rescale u) η := by
  intro t i hi v
  rw [group_units] at hi ⊢
  simp only [ExactAlgorithm.rescale,Coefficients.rescale,Units.smul_def,smul_mulVec] at hi ⊢
  have h := (columnGroup d t).smul_mem (u i : K) hi
  rw [smul_smul,Units.mul_inv,one_smul] at h
  exact (columnGroup d t).smul_mem _ (hg t i h v)

theorem forbid_exception (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : ColGeneral d η) (w : firstD d η)
    (hw : ∀ u : ProfileCol K, input d η u * w.val = 0 → u = 0)
    (a : ProfileCol K) (k : Fin 21) (v b : ProfileCol K)
    (hb : d.V k *ᵥ b = v) (hv : v ≠ 0)
    (h0 : a ⬝ᵥ (d.U k *ᵥ η) = 0) (hne : a ⬝ᵥ (d.U k *ᵥ v) ≠ 0)
    (hz : ∀ i, w.val i ≠ 0 → i ≠ k → ∀ t, a ⬝ᵥ (d.U i *ᵥ (d.V k *ᵥ t)) = 0) :
    False := by
  let G := {i | w.val i ≠ 0 ∧ i ≠ k}
  let S := columnGroup d (G,k)
  have hle : S ≤ coordinateHyperplane a := by
    apply iSup_le
    rintro i _ ⟨t,rfl⟩
    change a ⬝ᵥ ((d.U i.val * d.V k) *ᵥ t) = 0
    rw [← mulVec_mulVec]
    exact hz _ i.property.1 i.property.2 t
  have hk : d.U k *ᵥ η ∉ S := by
    intro h
    exact hne (hle (hg (G,k) k h v))
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hk
  let f := (dotProductEquiv K (Fin 3)).symm φ
  have hf (x : ProfileCol K) : f ⬝ᵥ x = φ x :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) x
  let c := (f ⬝ᵥ (d.U k *ᵥ v)) / (a ⬝ᵥ (d.U k *ᵥ v))
  have he : f - c • a = 0 := by
    apply free_all_columns d η hn w hw v hv
    intro i hi
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    by_cases hik : i = k
    · subst i;unfold c;rw [div_mul_cancel₀ _ hne,sub_self]
    have hm : d.U i *ᵥ v ∈ S := by
      apply le_iSup (fun j : G => (d.U j.val * d.V k).mulVecLin.range) ⟨i,hi,hik⟩
      refine ⟨b,?_⟩
      change (d.U i * d.V k) *ᵥ b = _
      rw [← mulVec_mulVec,hb]
    rw [hf,show φ (d.U i *ᵥ v) = 0 from hker hm,
      show a ⬝ᵥ (d.U i *ᵥ v) = 0 from hle hm,mul_zero,sub_zero]
  apply hφ
  rw [← hf,sub_eq_zero.mp he,smul_dotProduct,h0,smul_zero]

#print axioms col_open
#print axioms forbid_exception
end R21.Joint
