import R21.CBadCount
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {D : Submodule K (Mat K)}

def Polar (D : Submodule K (Mat K)) (x u : Fin 3 → K) : Prop :=
  x ≠ 0 ∧ u ≠ 0 ∧ ∀ A ∈ D, u ⬝ᵥ (A *ᵥ x) = 0

theorem Polar.dual {x u : Fin 3 → K} (h : Polar D x u) :
    Polar (transposeSpace D) u x := by
  refine ⟨h.2.1,h.1,?_⟩
  intro A hA
  have he := h.2.2 Aᵀ hA
  rw [dotProduct_comm,Matrix.mulVec_transpose,← dotProduct_mulVec] at he
  exact he

theorem Defect.polar {x : Fin 3 → K} (h : Defect D x) : ∃ u, Polar D x u := by
  let F := (evalOn D x).range
  have hf : finrank K (coordinateOrthogonal F) = 1 := by
    unfold F
    rw [finrank_coordinateOrthogonal,h.2,Fintype.card_fin]
  have hn : coordinateOrthogonal F ≠ ⊥ := by intro he; rw [he,finrank_bot] at hf; omega
  obtain ⟨u,hu,hu0⟩ := (coordinateOrthogonal F).ne_bot_iff.mp hn
  refine ⟨u,h.1,hu0,?_⟩
  intro X hx
  rw [dotProduct_comm]
  exact hu _ (show X *ᵥ x ∈ F from ⟨⟨X,hx⟩,rfl⟩)

theorem Polar.plane {x u : Fin 3 → K} (h : Polar D x u) (hr : AllReads D) :
    (evalOn D x).range = coordinateHyperplane u := by
  have hle : (evalOn D x).range ≤ coordinateHyperplane u := by
    rintro _ ⟨A,rfl⟩
    exact h.2.2 A.val A.property
  apply Submodule.eq_of_le_of_finrank_eq hle
  have he := (hr x h.1).1
  have hh := finrank_coordinateHyperplane_add_one _ h.2.1
  rw [Fintype.card_fin] at hh
  have hu := Submodule.finrank_mono hle
  omega

theorem Polar.unique {x u v : Fin 3 → K} (h : Polar D x u) (g : Polar D x v)
    (hr : AllReads D) : v ∈ K ∙ u := by
  let H := coordinateOrthogonal (evalOn D x).range
  have hm (y) (hy : Polar D x y) : y ∈ H := by
    rintro _ ⟨A,rfl⟩
    change (A.val *ᵥ x) ⬝ᵥ y = 0
    rw [dotProduct_comm]
    exact hy.2.2 _ A.property
  have hd : finrank K H = 1 := by
    unfold H
    rw [finrank_coordinateOrthogonal,h.plane hr,Fintype.card_fin]
    have hh := finrank_coordinateHyperplane_add_one _ h.2.1
    rw [Fintype.card_fin] at hh
    omega
  have he : (K ∙ u) = H := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (hm u h)) ((finrank_span_singleton h.2.1).trans hd.symm)
  rw [he]
  exact hm v g

theorem AllReads.dual (h : AllReads D) : AllReads (transposeSpace D) := by
  intro v hv
  rw [trans_twice]
  exact (h v hv).symm

theorem Polar.distinct {x y u v : Fin 3 → K} (h : Polar D x u) (g : Polar D y v)
    (hr : AllReads D) (hn : y ∉ K ∙ x) : v ∉ K ∙ u := by
  intro hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  have hu : c ≠ 0 := by intro he;rw [he,zero_smul] at hc;exact g.2.1 hc.symm
  apply hn
  apply h.dual.unique _ hr.dual
  refine ⟨h.2.1,g.1,?_⟩
  intro A ha
  have ht := g.dual.2.2 A ha
  rw [← hc,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left hu

theorem units_of_basis (f : Fin 3 → Fin 3 → K) (hf : LinearIndependent K f) :
    ∃ A : (Mat K)ˣ, ∀ j, (A : Mat K) *ᵥ Pi.single j 1 = f j := by
  let M : Mat K := Matrix.of fun i j => f j i
  have hi : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have he : ∑ i, v i • f i = 0 := by
      funext j
      simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
        using congrFun hv j
    exact funext (Fintype.linearIndependent_iff.mp hf v he)
  have hu : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi)
  refine ⟨hu.unit,?_⟩
  intro j
  change M *ᵥ Pi.single j 1 = _
  funext i
  simp [M]

theorem last_unit (x : Fin 3 → K) (hx : x ≠ 0) :
    ∃ Q : (Mat K)ˣ, (Q : Mat K) *ᵥ Pi.single 2 1 = x := by
  obtain ⟨b,j,hb⟩ := exists_basis_containing_nonzero (Pi.basisFun K (Fin 3)) x hx
  obtain ⟨Q,hQ⟩ := units_of_basis (b ∘ Equiv.swap (2 : Fin 3) j)
    (b.linearIndependent.comp _ (Equiv.swap _ _).injective)
  exact ⟨Q,by rw [hQ];simp [hb]⟩

end R21
