import R21.TPinned
set_option autoImplicit false
set_option maxHeartbeats 720000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure MvPolynomial
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem pinned_low [Infinite K] (c : PhysicalAtom d.rotate) (i k : Fin 21)
    (hk : k ∈ c.support) (hi : i ∈ c.support) (hne : k ≠ i)
    (r : ProfileCol K) (hr : r ⬝ᵥ (d.U k *ᵥ c.first) = 0)
    (hrp : r ⬝ᵥ (d.U i *ᵥ c.first) ≠ 0)
    (hd : R21.Joint.Dense (Pinned d c i k r)) : (d.U i).rank ≤ 1 := by
  let p := c.first
  let s := c.last
  let A := readForm (d.U i) r
  let S := readForm (d.U i) s
  have hsp : s ⬝ᵥ (d.U k *ᵥ p) ≠ 0 := by
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val k ≠ 0 at hk
    rw [Coefficients.alpha_hyperplaneInput_apply] at hk
    exact hk
  have hp : A p ≠ 0 := hrp
  have he : poly S * C (A p) - poly A * C (S p) = 0 := by
    apply dense_poly hd
    intro t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := ht
    rw [map_sub,map_mul,map_mul,poly_eval,poly_eval,eval_C,eval_C]
    exact sub_eq_zero.mpr he
  have hker (u : ProfileCol K) (hu : A u = 0) : d.U i *ᵥ u = 0 := by
    have hsu : s ⬝ᵥ (d.U i *ᵥ u) = 0 := by
      have hh := congrArg (eval u) he
      rw [map_sub,map_mul,map_mul,poly_eval,poly_eval,eval_C,eval_C,hu,zero_mul,sub_zero,map_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_right hp
    by_contra hnu
    have hpair : LinearIndependent K ![d.U i *ᵥ u,d.U k *ᵥ p] := by
      rw [linearIndependent_fin2]
      refine ⟨fun h => hsp (by rw [show d.U k *ᵥ p = 0 from h,dotProduct_zero]),fun a ha => ?_⟩
      change a • (d.U k *ᵥ p) = d.U i *ᵥ u at ha
      rw [← ha,dotProduct_smul,smul_eq_mul] at hsu
      rw [(mul_eq_zero.mp hsu).resolve_right hsp,zero_smul] at ha
      exact hnu ha.symm
    obtain ⟨l,_,hlu,hl,_,_⟩ := two_independent_dual_rows _ _ hpair
    have hli : LinearIndependent K ![r,l] := by
      rw [linearIndependent_fin2]
      refine ⟨?_,?_⟩
      · intro eq;change l = 0 at eq;rw [eq,zero_dotProduct] at hlu;exact zero_ne_one hlu
      intro a he
      change a • l = r at he
      change r ⬝ᵥ (d.U i *ᵥ u) = 0 at hu
      rw [← he,smul_dotProduct,hlu,smul_eq_mul,mul_one] at hu
      rw [hu,zero_smul] at he
      exact hrp (by rw [← he,zero_dotProduct])
    obtain ⟨g,e,hg,hE⟩ := one_spare c k i hk hi hne
    have hP : R21.Joint.Dense (DoubleRead d p l r g e A (readForm (d.U i) l)) := by
      intro q hq
      obtain ⟨t,ht,hg'⟩ := hd q hq
      exact ⟨t,ht,pinned_to_double c i k l r g e hl hr hli hg hE t hg'⟩
    obtain ⟨b,hb⟩ := double_read_forces_fixed d p l r g e A _ hp hli hP
    have h0 := hb u
    rw [hu,mul_zero] at h0
    exact zero_ne_one (h0.symm.trans hlu)
  have hle : (d.U i).mulVecLin.range ≤ Submodule.span K {d.U i *ᵥ p} := by
    rintro _ ⟨v,rfl⟩
    have hh := hker (v - (A v / A p) • p) (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self])
    rw [mulVec_sub,mulVec_smul,sub_eq_zero] at hh
    exact Submodule.mem_span_singleton.mpr ⟨_,hh.symm⟩
  have hnu : d.U i *ᵥ p ≠ 0 := fun h => hrp (by rw [show d.U i *ᵥ c.first = 0 from h,dotProduct_zero])
  have hh := Submodule.finrank_mono hle
  rwa [Matrix.finrank_range_mulVecLin,finrank_span_singleton hnu] at hh

#print axioms pinned_low
end R21.Pole
