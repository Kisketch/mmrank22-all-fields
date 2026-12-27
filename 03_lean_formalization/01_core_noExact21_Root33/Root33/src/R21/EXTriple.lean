import R21.EXSafe
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
open MvPolynomial

def Safe (d : Full K) (η : Col K) : Prop :=
  ∀ j : Fin 3 → Fin 21, ∀ h : ∀ i, IsUnit (d.U (j i)),
    Avoids (Submodule.span K (Set.range fun i => (h i).unit.inv)) η

theorem safe_open (d : Full K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, eval η p ≠ 0 → Safe d η := by
  let J := {j : Fin 3 → Fin 21 // ∀ i, IsUnit (d.U (j i))}
  let f := fun j : J => fun i => (j.property i).unit.inv
  let S := fun j : J => Submodule.span K (Set.range (f j))
  have hd (j : J) : finrank K (S j) ≤ 3 := finrank_range_le_card (R := K) (f j)
  have hx (j : J) : f j 0 ∈ S j := Submodule.subset_span ⟨0,rfl⟩
  have hu (j : J) : IsUnit (f j 0) := ((j.property 0).unit⁻¹).isUnit
  choose p hp h using fun j => avoid_subspace (hd j) (f j 0) (hx j) (hu j)
  obtain ⟨q,hq,hh⟩ := polynomial_open_finset p hp
  exact ⟨q,hq,fun η hη j hj => h ⟨j,hj⟩ η (hh η hη _)⟩

theorem safe_rescale (hs : Safe d η) (u : Fin 21 → Kˣ) : Safe (d.rescale u) η := by
  intro j hj
  let a := fun i => ((u (j i))⁻¹ : Kˣ).val
  have he (i) : (d.rescale u).U (j i) = a i • d.U (j i) := rfl
  have hm (i) : IsUnit (d.U (j i)) := by
    have hh := hj i
    rw [he,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,isUnit_iff_ne_zero] at hh
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hh).2)
  have eq (i) : (hj i).unit.inv = (a i)⁻¹ • (hm i).unit.inv := by
    have hx : d.U (j i) * (hm i).unit.inv = 1 := (hm i).unit.val_inv
    have hz : (d.rescale u).U (j i) * ((a i)⁻¹ • (hm i).unit.inv) = 1 := by
      rw [he,Matrix.smul_mul,Matrix.mul_smul,hx,smul_smul,mul_inv_cancel₀ (show a i ≠ 0 from Units.ne_zero _),one_smul]
    have hh := congrArg (fun M : Box K => (hj i).unit.inv * M) hz
    rw [← Matrix.mul_assoc,show (hj i).unit.inv * (d.rescale u).U (j i) = 1 from
      (hj i).unit.inv_val,Matrix.one_mul,Matrix.mul_one] at hh
    exact hh.symm
  intro X hX
  apply hs j hm X
  have hl : Submodule.span K (Set.range fun i => (hj i).unit.inv) ≤
      Submodule.span K (Set.range fun i => (hm i).unit.inv) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (hj i).unit.inv ∈ Submodule.span K (Set.range fun t => (hm t).unit.inv)
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  exact hl hX

theorem ready_open (d : Full K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, eval η p ≠ 0 →
      ∀ u : Fin 21 → Kˣ, MatrixColumnGeneric (d.rescale u).U η ∧
        General (d.rescale u) η ∧ Safe (d.rescale u) η := by
  obtain ⟨p,hp,h1⟩ := safe_open d
  obtain ⟨q,hq,h2⟩ := general_open d
  obtain ⟨r,hr,h3⟩ := polynomial_open_column_hyperplane d.U (fun _ : Unit => (⊥ : Submodule K (Col K)))
  refine ⟨p*q*r,mul_ne_zero (mul_ne_zero hp hq) hr,?_⟩
  intro η hη u
  rw [map_mul,map_mul] at hη
  obtain ⟨hpq,hr'⟩ := mul_ne_zero_iff.mp hη
  obtain ⟨hp',hq'⟩ := mul_ne_zero_iff.mp hpq
  exact ⟨(matrixColumnGeneric_smul_iff d.U (fun i => ((u i)⁻¹ : Kˣ).val)
    (fun _ => Units.ne_zero _) η).mpr (h3 η hr').2.1,
    general_rescale (h2 η hq') u,safe_rescale (h1 η hp') u⟩

end R21.W
