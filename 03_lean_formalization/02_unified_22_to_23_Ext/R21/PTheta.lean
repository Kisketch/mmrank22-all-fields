import R21.PLineFew
import MMRank.TensorRank
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K] {d : Alg21 K} {η r : ProfileCol K}
  {w : Fin 21 → K} {J : (Mat K)ˣ}

noncomputable abbrev perp (d : Alg21 K) (η : ProfileCol K) :=
  coordinateOrthogonal (d.toCoefficients.alphaOn (coordinateHyperplane η) * d.toCoefficients.gamma.range)

theorem LineData.two_read (h : LineData d η r w J) (hn : η ≠ 0)
    (hd : finrank K (perp d η) ≤ 7) (t : ProfileCol K) (ht : r ⬝ᵥ t = 0) :
    ∃ (u v : ProfileCol K) (B C : Mat K), LinearIndependent K ![u,v] ∧
      B *ᵥ η = 0 ∧ C *ᵥ η = 0 ∧
      d.toCoefficients.beta B = d.toCoefficients.alpha (vecMulVec t u) * w ∧
      d.toCoefficients.beta C = d.toCoefficients.alpha (vecMulVec t v) * w := by
  let V := perp d η
  let F := coordinateHyperplane η
  let N := d.toCoefficients.betaInto F
  have hf := finrank_coordinateHyperplane_add_one η hn
  rw [Fintype.card_fin] at hf
  have hF : finrank K F = 2 := Nat.add_right_cancel hf
  have hN : finrank K N = 6 := by
    unfold N
    rw [d.finrank_betaInto,Fintype.card_fin,hF]
  have hle : N ≤ V := (le_coordinateOrthogonal_mul_iff _ _ _).mpr
    (d.restricted_product_le_orthogonal F)
  let f := (LinearMap.mulRight K w).comp (d.toCoefficients.alpha.comp (vecMulVecBilin K K t))
  let g := N.mkQ.comp f
  have hr : g.range ≤ V.map N.mkQ := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,h.in_perp hn t ht v,rfl⟩
  have hm := Submodule.finrank_mono hr
  have hh := finrank_map_mkQ_add N V
  rw [sup_eq_right.mpr hle,hN] at hh
  have hk := g.finrank_range_add_finrank_ker
  have h3 : finrank K (ProfileCol K) = 3 := by simp [ProfileCol]
  rw [h3] at hk
  change finrank K V ≤ 7 at hd
  have h2 : 2 ≤ finrank K g.ker := by omega
  obtain ⟨u,hu,v,hv,hi⟩ := independent_in_plane _ h2
  have aux (x : ProfileCol K) (hx : x ∈ g.ker) :
      ∃ B : Mat K, B *ᵥ η = 0 ∧ d.toCoefficients.beta B =
      d.toCoefficients.alpha (vecMulVec t x) * w := by
    have hmem : f x ∈ N := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨B,hB,hb⟩ := hmem
    refine ⟨B,?_,hb⟩
    funext i
    have hrow := (mem_matricesInto F B).mp hB (show B i ∈ B.vecMulLinear.range from
      ⟨Pi.single i 1,by simp; rfl⟩)
    change B i ⬝ᵥ η = 0
    rw [dotProduct_comm];exact hrow
  obtain ⟨B,hB,hb⟩ := aux u hu
  obtain ⟨C,hC,hc⟩ := aux v hv
  exact ⟨u,v,B,C,hi,hB,hC,hb,hc⟩

theorem exchange (d : Alg21 K) (w : Fin 21 → K) (t u v : ProfileCol K) (B C : Mat K)
    (hi : LinearIndependent K ![u,v])
    (hb : d.toCoefficients.beta B = d.toCoefficients.alpha (vecMulVec t u) * w)
    (hc : d.toCoefficients.beta C = d.toCoefficients.alpha (vecMulVec t v) * w) :
    B *ᵥ t = 0 ∧ C *ᵥ t = 0 := by
  have hm : B * vecMulVec t v = C * vecMulVec t u := by
    rw [d.exact_formula,d.exact_formula]
    change (∑ i, (d.toCoefficients.alpha (vecMulVec t v) i * d.toCoefficients.beta B i) • d.W i) =
      (∑ i, (d.toCoefficients.alpha (vecMulVec t u) i * d.toCoefficients.beta C i) • d.W i)
    rw [hb,hc]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    congr 1
    ring
  rw [mul_vecMulVec,mul_vecMulVec] at hm
  obtain ⟨a,b,hau,hav,hbu,hbv⟩ := two_independent_dual_rows u v hi
  have h1 := congrArg (fun A : Mat K => A *ᵥ a) hm
  have h2 := congrArg (fun A : Mat K => A *ᵥ b) hm
  rw [dotProduct_comm] at hau hav hbu hbv
  simp only [vecMulVec_mulVec,op_smul_eq_smul,hau,hav,hbu,hbv,one_smul,zero_smul] at h1 h2
  exact ⟨h2,h1.symm⟩

#print axioms LineData.two_read
#print axioms exchange
end R21.Flat
