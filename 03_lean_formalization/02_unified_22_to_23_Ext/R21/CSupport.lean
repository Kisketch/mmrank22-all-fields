import R21.CFive

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.no_waste (h : SliceCover U V W D J)
    (hd : finrank K D = 5) (h4 : FourLower D) (hc : J.card = 13)
    (f : Mat K →ₗ[K] K) (hf : ∀ A ∈ D, ∀ B : Mat K, f (B * A) = 0)
    (i : Fin 21) (hi : i ∈ J) : f (W i) = 0 := by
  by_contra hn
  let g : Mat K →ₗ[K] Mat K := LinearMap.id - f.smulRight ((f (W i))⁻¹ • W i)
  have hi0 : g (W i) = 0 := by
    change W i - f (W i) • (f (W i))⁻¹ • W i = 0
    rw [smul_inv_smul₀ hn,sub_self]
  have he : SliceCover U V (fun j => g (W j)) D (J.erase i) := by
    intro A hA B
    have hx : g (B * A) = B * A := by
      change B * A - f (B * A) • (f (W i))⁻¹ • W i = _
      rw [hf A hA B,zero_smul,sub_zero]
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
  have hu := he.five_lower hd h4
  rw [Finset.card_erase_of_mem hi,hc] at hu
  omega

theorem Exact21.full_read (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hd : finrank K E = 4) (h4 : FourLower (sliceSpace E))
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E)
    (v : Fin 3 → K) (hv : v ≠ 0) : ∃ A ∈ sliceSpace E, A *ᵥ v ≠ 0 := by
  by_contra! hz
  obtain ⟨h5,h13,hs⟩ := h.eight_to_thirteen E hd I hi he
  have hw (i : Fin 21) (hI : i ∈ Iᶜ) : W i *ᵥ v = 0 := by
    funext a
    let f : Mat K →ₗ[K] K :=
      { toFun := fun Y => (Y *ᵥ v) a
        map_add' := by intro X Y; simp [Matrix.add_mulVec]
        map_smul' := by intro c X; simp [Matrix.smul_mulVec] }
    exact hs.no_waste h5 h4 h13 f (by
      intro A hA B
      change ((B * A) *ᵥ v) a = 0
      rw [← Matrix.mulVec_mulVec,hz A hA,Matrix.mulVec_zero]
      rfl) i hI
  obtain ⟨B,hB,hb⟩ := few_separator (J := I) V (by omega)
  have hy (A : Mat K) : (B * A) *ᵥ v = 0 := by
    rw [h A B, Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hu : i ∈ I
    · rw [hb i hu,mul_zero,zero_smul,Matrix.zero_mulVec]
    · rw [Matrix.smul_mulVec,hw i (Finset.mem_compl.mpr hu),smul_zero]
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ hv
  apply hB
  ext a b
  have hh := hy (vecMulVec (Pi.single b 1) u)
  rw [← Matrix.mulVec_mulVec,vecMulVec_mulVec,hu] at hh
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using congrFun hh a

def evalOn (D : Submodule K (Mat K)) (v : Fin 3 → K) : D →ₗ[K] (Fin 3 → K) where
  toFun A := A.val *ᵥ v
  map_add' := by intro A B; simp [Matrix.add_mulVec]
  map_smul' := by intro c A; simp [Matrix.smul_mulVec]

theorem Exact21.read_dimension (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (hd : finrank K E = 4) (h4 : FourLower (sliceSpace E))
    (I : Finset (Fin 21)) (hi : I.card = 8) (he : ∀ i ∈ I, U i ∈ E)
    (v : Fin 3 → K) (hv : v ≠ 0) : 2 ≤ finrank K (evalOn (sliceSpace E) v).range := by
  obtain ⟨h5,h13,hs⟩ := h.eight_to_thirteen E hd I hi he
  obtain ⟨P,hp,hn⟩ := h.full_read E hd h4 I hi he v hv
  let f := evalOn (sliceSpace E) v
  let T := f.ker.map (sliceSpace E).subtype
  have ht : T ≤ sliceSpace E := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hz : ∀ A ∈ T, A *ᵥ v = 0 := by rintro _ ⟨x,hx,rfl⟩; exact hx
  have hlt : T < sliceSpace E := lt_of_le_of_ne ht (by
    intro hte
    exact hn (hz P (hte.symm ▸ hp)))
  have hlu := Submodule.finrank_lt_finrank_of_lt hlt
  have hk := f.finrank_range_add_finrank_ker
  rw [← (sliceSpace E).finrank_map_subtype_eq f.ker] at hk
  change finrank K f.range + finrank K T = finrank K (sliceSpace E) at hk
  change 2 ≤ finrank K f.range
  by_contra! h1
  have hu := hs.read_exclusion h5 h4 T ht (by omega) v hz P hp hn
  omega

end R21
