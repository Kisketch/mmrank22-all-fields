import R21.WMotion
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η) {x : Col K}

theorem external (hx : Common d η x) (T : Box K) (ht : T ∈ L d η) (y : Col K) :
    (x ⬝ᵥ y) • T = ∑ j : Out d η, (x ⬝ᵥ d.toCoefficients.physicalContraction y j.val T) • d.W j.val := by
  rw [← d.physicalContraction_reconstruction y T x]
  apply Finset.sum_congr_set ((G d η)ᶜ : Set (Fin 21)) _ _ (fun _ _ => rfl)
  intro j hj
  have hm : j ∈ G d η := by simpa using hj
  rw [hx j hm T ht y,zero_smul]

theorem out_indep (h : Five d η) (hx : Common d η x) (hx0 : x ≠ 0)
    (hc : (G d η).ncard = 17) : LinearIndependent K (fun j : Out d η => d.W j.val) := by
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one x hx0
  have hl : L d η ≤ Submodule.span K (Set.range (fun j : Out d η => d.W j.val)) := by
    intro T ht
    have he := external hx T ht y
    rw [dotProduct_comm,hy,one_smul] at he
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have hj : Fintype.card (Out d η) = 4 := by
    unfold Out
    rw [Set.fintypeCard_eq_ncard]
    have hh := (G d η).ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    omega
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [hj]
  exact le_antisymm (h.dimL.ge.trans (Submodule.finrank_mono hl))
    ((finrank_range_le_card (R := K) _).trans hj.le)

theorem out_scalar (h : Five d η) (hx : Common d η x) (hx0 : x ≠ 0)
    (hc : (G d η).ncard = 17) (j : Out d η) (T : Box K) (ht : T ∈ L d η) :
    ∃ a : K, (x ᵥ* d.V j.val) ᵥ* T ᵥ* d.U j.val = a • x := by
  let F := Fintype.linearCombination K (fun j : Out d η => d.W j.val)
  have hi : Function.Injective F := (injective_iff_map_eq_zero _).mpr (by
    intro v he
    exact funext (Fintype.linearIndependent_iff.mp (out_indep h hx hx0 hc) v
      ((Fintype.linearCombination_apply K _ v).symm.trans he)))
  let c := fun y : Col K => fun i : Out d η => x ⬝ᵥ d.toCoefficients.physicalContraction y i.val T
  have he (y) : F (c y) = (x ⬝ᵥ y) • T := (external hx T ht y).symm
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one x hx0
  have hv (y) : c y = (x ⬝ᵥ y) • c z := hi (by
    rw [map_smul,he,he,dotProduct_comm x z,hz,one_smul])
  refine ⟨c z j,?_⟩
  funext a
  have hh := congrFun (hv (Pi.single a 1)) j
  simp only [c,Coefficients.physicalContraction_apply,dotProduct_mulVec,dotProduct_single_one,
    Pi.smul_apply,smul_eq_mul] at hh ⊢
  rw [hh,mul_comm]

theorem out_identity (h : Five d η) (hx : Common d η x) (hx0 : x ≠ 0)
    (hc : (G d η).ncard = 17) (j : Out d η) :
    (x ᵥ* d.V j.val) ᵥ* d.W j.val ᵥ* d.U j.val = x := by
  let F := Fintype.linearCombination K (fun j : Out d η => d.W j.val)
  have hi : Function.Injective F := (injective_iff_map_eq_zero _).mpr (by
    intro v he
    exact funext (Fintype.linearIndependent_iff.mp (out_indep h hx hx0 hc) v
      ((Fintype.linearCombination_apply K _ v).symm.trans he)))
  funext a
  let y : Col K := Pi.single a 1
  have he : (fun i : Out d η => x ⬝ᵥ d.toCoefficients.physicalContraction y i.val (d.W j.val)) =
      Pi.single j (x ⬝ᵥ y) := by
    apply hi
    rw [show F (Pi.single j (x ⬝ᵥ y)) = (x ⬝ᵥ y) • d.W j.val by
      simp [F,Fintype.linearCombination_apply,Pi.single_apply]]
    exact (external hx _ (out_mem j) y).symm
  simpa only [y,Coefficients.physicalContraction_apply,dotProduct_mulVec,dotProduct_single_one,
    Pi.single_eq_same] using congrFun he j

end Frame
end R21.W
