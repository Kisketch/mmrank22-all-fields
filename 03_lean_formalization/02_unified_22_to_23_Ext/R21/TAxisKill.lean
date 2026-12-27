import R21.TSolid
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem narrow_axis (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (θ : Fin 21 → K) (hw : θ ∈ perp d η) (ξ : ProfileCol K)
    (hξ : ξ ⬝ᵥ a = 0) (l : Fin 21 → K) (hl : LiftAlong d η θ ξ l) :
    input d η a * l ∈ (narrow (J.val *ᵥ a) η).map d.toCoefficients.beta := by
  have hd := finrank_coordinateHyperplane_add_one a ha
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (coordinateHyperplane a) = 2 := Nat.add_right_cancel hd
  obtain ⟨p,hp,q,hq,hi⟩ := independent_in_plane _ h2.ge
  have hmem := hl a
  rw [hξ,zero_smul,sub_zero] at hmem
  obtain ⟨B,hB,hb⟩ := hmem
  have hη : B *ᵥ η = 0 := by
    funext j
    have hr := (mem_matricesInto _ _).mp hB (show B j ∈ B.vecMulLinear.range from
      ⟨Pi.single j 1,by simp;rfl⟩)
    change B j ⬝ᵥ η = 0
    rw [dotProduct_comm];exact hr
  refine ⟨B,narrow_mem _ _ _ hη ?_,hb⟩
  intro v
  have kill (r : ProfileCol K) (hr : r ≠ 0) (hru : a ⬝ᵥ r = 0) :
      ((↑(J⁻¹) : Mat K) *ᵥ (B *ᵥ v)) ⬝ᵥ r = 0 := by
    obtain ⟨w,hh⟩ := exists_dotProduct_eq_one r hr
    rw [dotProduct_comm] at hh
    have hz := all_squares hn c hf ht θ hw a r ha (by rw [dotProduct_comm];exact hru) J
      (square_mem J a y ha hy ht h r (Or.inr (by rw [dotProduct_comm];exact hru))) w hh ξ l hξ hl B hb
    rw [dotProduct_comm,dotProduct_mulVec,dotProduct_mulVec,hz,zero_dotProduct]
  have h1 := kill p (hi.ne_zero (0 : Fin 2)) hp
  have h2' := kill q (hi.ne_zero (1 : Fin 2)) hq
  obtain ⟨k,hk⟩ := two_q_annihilators_detect_line a p q _ ha hp hq hi h1 h2'
  refine Submodule.mem_span_singleton.mpr ⟨k,?_⟩
  rw [← mulVec_smul,← hk,mulVec_mulVec,Units.mul_inv,one_mulVec]

theorem lift_on_axis (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (θ : Fin 21 → K) (hw : θ ∈ perp d η) (hθ : θ ∉ bandB d η)
    (ξ : ProfileCol K) (hξ : ξ ⬝ᵥ a = 0) (l : Fin 21 → K)
    (hl : LiftAlong d η θ ξ l) (hz : input d η a * l = 0) : ξ = 0 := by
  by_contra hx
  obtain ⟨t,htξ⟩ := exists_dotProduct_eq_one ξ hx
  rw [dotProduct_comm] at htξ
  have hker (r : ProfileCol K) (hr : ξ ⬝ᵥ r = 0) : input d η r * l = 0 := by
    have hb := hl r
    rw [hr,zero_smul,sub_zero] at hb
    exact input_nz d η hn c hf a ha _ hb (by rw [mul_left_comm,hz,mul_zero])
  have eq (r : ProfileCol K) : input d η r * l = (ξ ⬝ᵥ r) • (input d η t * l) := by
    have hh := hker (r - (ξ ⬝ᵥ r) • t) (by rw [dotProduct_sub,dotProduct_smul,htξ,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul,sub_mul,smul_mul_assoc] at hh
    exact sub_eq_zero.mp hh
  have hρ := hl t
  rw [htξ,one_smul] at hρ
  have hle : bandB d η ≤ perp d η :=
    (le_coordinateOrthogonal_mul_iff _ _ _).mpr (d.restricted_product_le_orthogonal _)
  have htl : input d η t * l ∈ perp d η := by
    have hm := (perp d η).add_mem (hle hρ) hw
    rwa [sub_add_cancel] at hm
  have hlp : l ∈ perp d η := by
    have h1 := c.one_mem
    rw [hf] at h1
    obtain ⟨A,hA,hone⟩ := h1
    obtain ⟨r,hr⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have he : input d η r = 1 :=
      (congrArg d.toCoefficients.alpha (congrArg Subtype.val hr)).trans hone
    have hh := (perp d η).smul_mem (ξ ⬝ᵥ r) htl
    rwa [← eq,he,one_mul] at hh
  have hi : LinearIndependent K ![ξ,y] := by
    rw [linearIndependent_fin2]
    refine ⟨hy,fun k he => ?_⟩
    change k • y = ξ at he
    rw [← he,smul_dotProduct,smul_eq_mul] at hξ
    rw [(mul_eq_zero.mp hξ).resolve_right hs,zero_smul] at he
    exact hx he.symm
  obtain ⟨u,_,hu,huy,_,_⟩ := two_independent_dual_rows _ _ hi
  rw [dotProduct_comm] at hu huy
  have h0 := kill_nonaxial hn c hf ht J a y ha hy hs h l hlp ξ u
    (ne_zero_of_eq_one hu) hker huy
  rw [eq,hu,one_smul] at h0
  rw [h0,zero_sub] at hρ
  exact hθ (by simpa using (bandB d η).neg_mem hρ)

#print axioms narrow_axis
#print axioms lift_on_axis
end R21.Joint
