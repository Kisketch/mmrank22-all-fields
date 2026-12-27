import R21.HVariation
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

theorem mixed_ratio (t : ProfileCol K) (ht : V.P t) (j : Fin 21) (hz : F.Z (A.observed j) = 0) :
    F.X (A.observed j) * A.offset j t = V.δ t * F.Y (A.observed j) * A.primary j t := by
  have h := V.slope t ht j
  simp only [firstFactor,lastFactor,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hz,zero_mul,sub_zero] at h
  apply mul_right_cancel₀ (V.valid t ht).2.2.1
  linear_combination h

theorem factor_entry (j : Fin 21) :
    ∃ g : ProfileCol K → K, Germ V.P c.first g 0 ∧
      ∀ t, V.P t → A.offset j t * F.X (A.observed j) = V.δ t * g t := by
  by_cases hZ : F.Z (A.observed j) = 0
  · let g := fun t => F.Y (A.observed j) * A.primary j t
    have hg : Germ V.P c.first g (F.Y (A.observed j) * A.primary j c.first) :=
      (Germ.const _).mul (Germ.lin _)
    have he : F.Y (A.observed j) * A.primary j c.first = 0 := by
      by_cases h : A.primary j c.first = 0
      · rw [h,mul_zero]
      rw [(F.anchor_plane _ (prim_at_p _ h)).2,zero_mul]
    rw [he] at hg
    refine ⟨g,hg,?_⟩
    intro t ht
    unfold g
    rw [mul_comm (A.offset j t),V.mixed_ratio t ht j hZ,mul_assoc]
  have hD : F.firstFactor j c.first ≠ 0 := by rw [(F.base_factors j).1];exact neg_ne_zero.mpr hZ
  have hd : F.firstFactor j ≠ 0 := fun h => hD (DFunLike.congr_fun h _)
  let G := fun t => A.primary j t * F.lastFactor j t * F.X (A.observed j)
  let g := fun t => G t / F.firstFactor j t
  have hG : Germ V.P c.first G (G c.first) :=
    ((Germ.lin _).mul (Germ.lin _)).mul (Germ.const _)
  have hg := (Germ.lin (F.firstFactor j)).solve hG hD g
    (fun t ht => mul_div_cancel₀ _ (V.factor t ht j hd))
  have h0 : G c.first = 0 := by unfold G;rw [(F.base_factors j).2,mul_zero,zero_mul]
  rw [h0,zero_div] at hg
  refine ⟨g,hg,?_⟩
  intro t ht
  unfold g G
  rw [← mul_div_assoc,eq_div_iff (V.factor t ht j hd)]
  linear_combination F.X (A.observed j) * V.slope t ht j

theorem side_factor (u : ProfileCol K) (hu : c.last ⬝ᵥ u = 0) :
    ∃ g : ProfileCol K → K, Germ V.P c.first g 0 ∧
      ∀ t, V.P t → F.X t * (A.side t ⬝ᵥ u) = V.δ t * g t := by
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one A.x A.hx
  choose g hg he using V.factor_entry
  let z := fun j => r ⬝ᵥ (d.W j *ᵥ u)
  let f := fun j t => g j t * z j
  have hf : ∀ j, Germ V.P c.first (f j) 0 := by
    intro j
    simpa only [zero_mul] using (hg j).mul (Germ.const (z j))
  refine ⟨_,Germ.sum_zero Finset.univ f (fun j _ => hf j),?_⟩
  intro t ht
  have hh := congrArg (fun M : Mat K => r ⬝ᵥ (M *ᵥ u)) (test_sum (A := A) t (A.across t) F.X)
  rw [Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,vecMulVec_mulVec,
    op_smul_eq_smul,dotProduct_smul,hr,smul_eq_mul,smul_eq_mul,mul_one] at hh
  have ht0 : A.across t ⬝ᵥ u = A.side t ⬝ᵥ u := by
    rw [across,sub_dotProduct,smul_dotProduct,hu,smul_zero,sub_zero]
  rw [ht0] at hh
  rw [← hh,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  change (A.offset j t * F.X (A.observed j)) * z j = V.δ t * (g j t * z j)
  rw [he j t ht,mul_assoc]

#print axioms mixed_ratio
#print axioms factor_entry
#print axioms side_factor
end Variation
end Plane
end Axes
end R21.Solo
