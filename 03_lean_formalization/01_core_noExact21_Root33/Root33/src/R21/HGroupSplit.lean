import R21.HInterpolate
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

include V in
theorem correction_scalar (j k m : Fin 21) (hj : F.InMix j) (hk : F.InMix k) (hm : F.InMix m)
    (hne : F.correction j ≠ F.correction k) :
    ∃ q : K, F.correction m - F.correction k = q • (F.correction j - F.correction k) := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (V.correction_dir j k hj hk)
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (V.correction_dir m k hm hk)
  have hr0 : r ≠ 0 := fun h => hne (sub_eq_zero.mp (by rw [← hr,h,zero_smul]))
  exact ⟨s/r,by rw [← hs,← hr,smul_smul,div_mul_cancel₀ _ hr0]⟩

theorem alternatives (j k m : Fin 21) (hj : F.InMix j) (hk : F.InMix k) (hm : F.InMix m)
    (hne : F.correction j ≠ F.correction k) :
    invParam F j ≠ invParam F k ∧
      ((invParam F m = invParam F j ∧ F.correction m = F.correction j ∧
        F.signed (F.mainColumn V.r) m = F.signed (F.mainColumn V.r) j) ∨
       (invParam F m = invParam F k ∧ F.correction m = F.correction k ∧
        F.signed (F.mainColumn V.r) m = F.signed (F.mainColumn V.r) k)) := by
  obtain ⟨q,hq⟩ := V.correction_scalar j k m hj hk hm hne
  have h := V.equations j k hj hk
  have h' := V.equations m k hm hk
  rw [hq] at h'
  obtain ⟨hu,hw⟩ := V.transport h (sub_ne_zero.mpr hne) _ _ q h'
  have hi := V.independent_diff h (sub_ne_zero.mpr hne)
  rw [signed_eq j hj,signed_eq k hk,add_sub_add_right_eq_sub] at hi
  rw [signed_eq j hj,signed_eq k hk,signed_eq m hm,
    add_sub_add_right_eq_sub,add_sub_add_right_eq_sub] at hw
  refine ⟨(parameter_two _ _ _ _ hi).1,?_⟩
  rcases interpolate _ _ _ _ _ _ _ hi hq hw with ⟨h1,h2⟩|⟨h1,h2⟩
  · have hq1 : q = 1 := by
      rw [h2] at hq
      exact smul_left_injective K (sub_ne_zero.mpr hne) (hq.symm.trans (one_smul K _).symm)
    rw [hq1,one_smul] at hu
    exact Or.inl ⟨h1,h2,by simpa only [sub_add_cancel] using congrArg (fun z => z + F.signed (F.mainColumn V.r) k) hu⟩
  rw [h2,sub_self] at hq
  have hq0 := (smul_eq_zero.mp hq.symm).resolve_right (sub_ne_zero.mpr hne)
  rw [hq0,zero_smul] at hu
  exact Or.inr ⟨h1,h2,sub_eq_zero.mp hu⟩

theorem group_split :
    (∀ i j, F.InMix i → F.InMix j → F.correction i = F.correction j) ∨
    ∃ i j, F.InMix i ∧ F.InMix j ∧ invParam F i ≠ invParam F j ∧
    ∀ m, F.InMix m →
      ((invParam F m = invParam F i ∧ F.correction m = F.correction i ∧
        F.signed (F.mainColumn V.r) m = F.signed (F.mainColumn V.r) i) ∨
       (invParam F m = invParam F j ∧ F.correction m = F.correction j ∧
        F.signed (F.mainColumn V.r) m = F.signed (F.mainColumn V.r) j)) := by
  by_cases h : ∀ i j, F.InMix i → F.InMix j → F.correction i = F.correction j
  · exact Or.inl h
  push Not at h
  obtain ⟨i,j,hi,hj,hne⟩ := h
  exact Or.inr ⟨i,j,hi,hj,(V.alternatives i j i hi hj hi hne).1,
    fun m hm => (V.alternatives i j m hi hj hm hne).2⟩

#print axioms alternatives
#print axioms group_split
end Variation
end Plane
end Axes
end R21.Solo
