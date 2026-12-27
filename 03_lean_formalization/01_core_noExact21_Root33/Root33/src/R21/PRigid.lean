import R21.PHighOpen
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K]

theorem rigid_direction (A B : Mat K) (η : ProfileCol K) (ha : A *ᵥ η ≠ 0)
    (he : A *ᵥ η = B *ᵥ η)
    (hg : ∀ x : ProfileCol K, ∀ a b, (A *ᵥ x) a * (B *ᵥ x) b =
      (A *ᵥ x) b * (B *ᵥ x) a) (hr : 2 ≤ A.rank) : A = B := by
  let u := A *ᵥ η
  let L := Submodule.span K {u}
  have aux (x : ProfileCol K) (hx : A *ᵥ x ≠ B *ᵥ x) : A *ᵥ x ∈ L := by
    let v := A *ᵥ x - B *ᵥ x
    have hne : v ≠ 0 := sub_ne_zero.mpr hx
    have hcol (i j) : u i * v j - u j * v i = 0 := by
      have hh := hg (η+x) i j
      rw [mulVec_add,mulVec_add,← he] at hh
      simp only [Pi.add_apply] at hh
      simp only [u,v,Pi.sub_apply]
      linear_combination (hg x i j) - hh
    obtain ⟨k,hk⟩ := exists_smul_of_cross_products_zero u v ha hcol
    obtain ⟨l,hl⟩ := exists_smul_of_cross_products_zero v (A *ᵥ x) hne (by
      intro i j
      simp only [v,Pi.sub_apply]
      linear_combination hg x i j)
    rw [hl,hk]
    exact L.smul_mem l (L.smul_mem k (Submodule.mem_span_singleton_self _))
  by_contra h
  obtain ⟨v,hv⟩ : ∃ v, A *ᵥ v ≠ B *ᵥ v := by
    by_contra! hx
    apply h
    ext i j
    simpa using congrFun (hx (Pi.single j 1)) i
  have hl : A.mulVecLin.range ≤ L := by
    rintro _ ⟨x,rfl⟩
    change A *ᵥ x ∈ L
    by_cases hx : A *ᵥ x = B *ᵥ x
    · have hm : A *ᵥ (x+v) ≠ B *ᵥ (x+v) := by
        rw [mulVec_add,mulVec_add,hx]
        exact fun eq => hv (add_left_cancel eq)
      have hh := L.sub_mem (aux _ hm) (aux _ hv)
      rwa [mulVec_add,add_sub_cancel_right] at hh
    exact aux x hx
  have hu := Submodule.finrank_mono hl
  rw [Matrix.finrank_range_mulVecLin,show L = Submodule.span K {u} from rfl,
    finrank_span_singleton (show u ≠ 0 from ha)] at hu
  omega

theorem no_supported_relation (d : Alg21 K) (i : Fin 21) (w : Fin 21 → K) (hi : w i ≠ 0)
    (hs : ∀ j, w j ≠ 0 → d.U j = d.U i)
    (hw : w ∈ coordinateOrthogonal d.toCoefficients.gamma.range) : False := by
  let V : Terms K := fun j => d.V j - (w j / w i) • d.V i
  have hV : V i = 0 := by simp [V,div_self hi]
  have hform (C A : Mat K) :
      A*C = ∑ j, (trace (d.W j*C) * trace (d.U j*A)) • V j := by
    have hz : ∑ j, trace (d.W j*C) * w j = 0 := hw _ ⟨C,rfl⟩
    have hsum : ∑ j, (trace (d.W j*C) * trace (d.U j*A)) * (w j / w i) = 0 := by
      calc
        _ = (∑ j, trace (d.W j*C) * w j) * (trace (d.U i*A) / w i) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : w j = 0
          · simp [hj]
          rw [hs j hj];ring
        _ = 0 := by rw [hz,zero_mul]
    simp only [V,smul_sub,Finset.sum_sub_distrib,smul_smul,← Finset.sum_smul,hsum,zero_smul,sub_zero]
    exact d.rotate.rotate.exact_formula C A
  let e : Alg21 K := ⟨⟨d.W,d.U,V⟩,hform⟩
  exact (e.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl i).2.2 hV

#print axioms rigid_direction
#print axioms no_supported_relation
end R21.Flat
