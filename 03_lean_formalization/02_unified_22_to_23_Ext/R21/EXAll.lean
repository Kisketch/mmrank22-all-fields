import R21.EXTie
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
theorem bracket_smul (x v : Col K) (c : K) (a : PairIx) :
    bracket x (c • v) a = c * bracket x v a := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul]
  ring

theorem tied_rescale (d : Full K) (S : Submodule K (Box K)) (u : Fin 21 → Kˣ) (x : Col K) :
    Tied (d.rescale u) S x ↔ Tied d S x := by
  let k := fun i => ((u i)⁻¹ : Kˣ).val
  have he (i : Fin 21) (T : Box K) : (d.rescale u).toCoefficients.physicalContraction x i T =
      k i • d.toCoefficients.physicalContraction x i T := by
    change d.V i *ᵥ (T *ᵥ ((k i • d.U i) *ᵥ x)) = _
    rw [smul_mulVec,mulVec_smul,mulVec_smul]
    rfl
  unfold Tied Linked
  simp only [he,bracket_smul]
  have eq (a b c g : K) (i j : Fin 21) : k i * a * (k j * b) = k i * c * (k j * g) ↔ a*b=c*g := by
    rw [mul_mul_mul_comm,mul_mul_mul_comm (k i) c]
    exact mul_right_inj' (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
  exact forall_congr' (fun i => forall_congr' (fun j => forall_congr' (fun T =>
    forall_congr' (fun _ => forall_congr' (fun U => forall_congr' (fun _ =>
      forall_congr' (fun a => forall_congr' (fun b => eq _ _ _ _ i j))))))))

theorem general_rescale (h : General d η) (u : Fin 21 → Kˣ) : General (d.rescale u) η := by
  intro J
  have hs : Submodule.span K ((d.rescale u).W '' J) = Submodule.span K (d.W '' J) :=
    span_image_smul_eq d.W (fun j => (u j).val) (fun j => Units.ne_zero _) J
  rw [hs,tied_rescale]
  intro ht y
  rw [tied_rescale]
  exact h J ht y

namespace Defect
variable (p : Defect d η)

include p
theorem nonzero_column (j : Fin 21) : d.U j *ᵥ η ≠ 0 := by
  obtain ⟨v,hv⟩ := read_exists p.five.good.1 p.five.one
  intro he
  have hz := d.toCoefficients.alpha_hyperplaneInput_apply η v j
  rw [hyperplaneInput_val,hv,he,dotProduct_zero,Pi.one_apply] at hz
  exact one_ne_zero hz

theorem kernel (j : Fin 21) (hu : ¬ IsUnit (d.U j)) :
    ∃ q : Col K, q ∉ K ∙ η ∧ d.U j *ᵥ q = 0 := by
  have hk : (d.U j).mulVecLin.ker ≠ ⊥ :=
    fun h => hu (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp h))
  obtain ⟨q,hq,h0⟩ := (d.U j).mulVecLin.ker.ne_bot_iff.mp hk
  change d.U j *ᵥ q = 0 at hq
  refine ⟨q,?_,hq⟩
  intro h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [mulVec_smul,smul_eq_zero] at hq
  exact h0 (by rw [hq.resolve_right (p.nonzero_column j),zero_smul])

theorem fixed_all (hg : General d η) (j : Fin 21) (hj : j ∈ p.highSet)
    (hu : ¬ IsUnit (d.U j)) : ∀ x, Tied d (L d η) x := by
  obtain ⟨q,hq,h0⟩ := p.kernel j hu
  have he := p.stationary j hj q hq h0
  have ht := p.link
  rw [he] at ht ⊢
  exact hg _ ht

theorem all_singular (j : Fin 21) (hj : j ∈ p.highSet) (hu : ¬ IsUnit (d.U j))
    (i : Fin 21) (hi : i ∈ G d η) : ¬ IsUnit (d.U i) := by
  obtain ⟨q,hq,h0⟩ := p.kernel j hu
  obtain ⟨a,ha⟩ := p.proportional j hj q h0 i hi
  intro hm
  exact hq (Submodule.mem_span_singleton.mpr ⟨a,Matrix.mulVec_injective_iff_isUnit.mpr hm
    (by rw [mulVec_smul,ha])⟩)

end Defect
end R21.W
