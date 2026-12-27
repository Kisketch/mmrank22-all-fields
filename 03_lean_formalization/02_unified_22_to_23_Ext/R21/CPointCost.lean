import R21.CVCost

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {D : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def readEntry (v : Fin 3 → K) (r : Fin 3) : Mat K →ₗ[K] K where
  toFun A := (A *ᵥ v) r
  map_add' := by intro X Y; simp [Matrix.add_mulVec]
  map_smul' := by intro c X; simp [Matrix.smul_mulVec]

theorem SliceCover.remove_v (h : SliceCover U V W D J)
    (v : Fin 3 → K) (hz : ∀ A ∈ D, A *ᵥ v = 0)
    (i : Fin 21) (r : Fin 3) (hi : (W i *ᵥ v) r ≠ 0) :
    ∃ Z : Terms K, SliceCover U V Z D (J.erase i) ∧
      ∀ j, ∃ c : K, Z j = W j - c • W i := by
  let f := readEntry v r
  let g : Mat K →ₗ[K] Mat K := LinearMap.id - f.smulRight ((f (W i))⁻¹ • W i)
  have hi0 : g (W i) = 0 := by
    change W i - f (W i) • (f (W i))⁻¹ • W i = 0
    rw [smul_inv_smul₀ (show f (W i) ≠ 0 from hi),sub_self]
  refine ⟨fun j => g (W j),?_,?_⟩
  · intro A hA B
    have hx : g (B * A) = B * A := by
      change B * A - ((B * A) *ᵥ v) r • (f (W i))⁻¹ • W i = _
      rw [← Matrix.mulVec_mulVec,hz A hA,Matrix.mulVec_zero,Pi.zero_apply,zero_smul,sub_zero]
    have he := congrArg g (h A hA B)
    rw [hx,map_sum] at he
    simp only [map_smul] at he
    refine he.trans ?_
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro j hj hj'
    have hji : j = i := by
      by_contra hne
      exact hj' (Finset.mem_erase.mpr ⟨hne,hj⟩)
    subst j
    change (trace (U i * A) * trace (V i * B)) • g (W i) = 0
    rw [hi0,smul_zero]
  · intro j
    refine ⟨f (W j) * (f (W i))⁻¹,?_⟩
    change W j - f (W j) • (f (W i))⁻¹ • W i = _
    rw [smul_smul]

theorem SliceCover.ten_v (h : SliceCover U V W D J) (hd : 3 ≤ finrank K D)
    (hc : J.card ≤ 10) (v : Fin 3 → K) (hz : ∀ A ∈ D, A *ᵥ v = 0) :
    ∃ F : Submodule K (Fin 3 → K), 2 ≤ finrank K F ∧
      ∀ i ∈ J, ∀ y ∈ F, y ⬝ᵥ (W i *ᵥ v) = 0 := by
  classical
  by_cases hn : ∃ i ∈ J, W i *ᵥ v ≠ 0
  · obtain ⟨i,hi,hv⟩ := hn
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
    obtain ⟨Z,hZ,hg⟩ := h.remove_v v hz i r hr
    have hf := finrank_coordinateHyperplane_add_one _ hv
    rw [Fintype.card_fin] at hf
    refine ⟨coordinateHyperplane (W i *ᵥ v),by omega,?_⟩
    intro j hj y hy
    change (W i *ᵥ v) ⬝ᵥ y = 0 at hy
    rw [dotProduct_comm]
    by_cases he : j = i
    · rwa [he]
    have hj' := Finset.mem_erase.mpr ⟨he,hj⟩
    have h0 : Z j *ᵥ v = 0 := by
      by_contra hne
      obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
      obtain ⟨_,hh,_⟩ := hZ.remove_v v hz j a ha
      have hu := hh.three_lower hd
      rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi] at hu
      omega
    obtain ⟨c,hc'⟩ := hg j
    rw [hc',Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at h0
    rw [h0,smul_dotProduct,hy,smul_zero]
  · push Not at hn
    refine ⟨⊤,by simp [Module.finrank_fintype_fun_eq_card],?_⟩
    intro i hi y _
    rw [hn i hi,dotProduct_zero]

theorem SliceCover.point_cost (h : SliceCover U V W D J) (hc : J.card = 13)
    (v : Fin 3 → K) (hd : 3 ≤ finrank K (vanishAt D v))
    (he : 2 ≤ finrank K (evalOn D v).range)
    (S : Finset (Fin 21)) (hs : S ⊆ J) (hz : ∀ i ∈ S, vanishAt D v ≤ cutSpace D (U i)) :
    S.card ≤ 2 := by
  by_contra! hn
  obtain ⟨B,hB,h3⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  have hb := hB.trans hs
  have hcov : SliceCover U V W (vanishAt D v) (J \ B) := by
    intro X hx A
    rw [h X ((vanish_iff _ _).mp hx).1 A]
    symm
    apply Finset.sum_subset Finset.sdiff_subset
    intro i hi hnot
    have hi' : i ∈ B := by
      by_contra hni
      exact hnot (Finset.mem_sdiff.mpr ⟨hi,hni⟩)
    rw [((cut_mem _ _).mp (hz i (hB hi') hx)).2,zero_mul,zero_smul]
  obtain ⟨F,hf,hfz⟩ := hcov.ten_v hd (by rw [Finset.card_sdiff_of_subset hb,hc,h3]) v
    (fun A ha => ((vanish_iff _ _).mp ha).2)
  have hu := h.vcost v B hb F hf (fun i hi hn => hfz i (Finset.mem_sdiff.mpr ⟨hi,hn⟩))
  omega

end R21
