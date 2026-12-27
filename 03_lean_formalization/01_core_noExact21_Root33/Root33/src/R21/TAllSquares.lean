import R21.TPerpLift
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

noncomputable def square (J : (Mat K)ˣ) (v : ProfileCol K) :=
  vecMulVec v (v ᵥ* (↑(J⁻¹) : Mat K))

theorem square_mem (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (ht : profile d η = (2,4,1)) (h : AxisForm d η J a y)
    (v : ProfileCol K) (hv : v = y ∨ v ⬝ᵥ a = 0) : square J v ∈ envelope d η := by
  apply (exact_space d η ht J a y ha hy h _).mpr
  rw [square,vecMulVec_mul,vecMul_vecMul,Units.inv_mul,vecMul_one]
  constructor
  · rw [Matrix.IsSymm,transpose_vecMulVec]
  rw [vecMulVec_mulVec,op_smul_eq_smul]
  rcases hv with rfl|hv
  · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hv,zero_smul]
  exact Submodule.zero_mem _

theorem all_squares (hn : η ≠ 0) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (θ : Fin 21 → K) (hw : θ ∈ perp d η) (u q : ProfileCol K) (hu0 : u ≠ 0) (hqu : q ⬝ᵥ u = 0)
    (J : (Mat K)ˣ) (hs : square J q ∈ envelope d η)
    (w : ProfileCol K) (hqw : q ⬝ᵥ w = 1)
    (ξ : ProfileCol K) (l : Fin 21 → K) (hξ : ξ ⬝ᵥ u = 0)
    (h : LiftAlong d η θ ξ l) (B : Mat K)
    (hb : d.toCoefficients.beta B = input d η u * l) :
    (q ᵥ* (↑(J⁻¹) : Mat K)) ᵥ* B = 0 := by
  have kill (ζ : ProfileCol K) (k : Fin 21 → K) (D : Mat K)
      (hz : LiftAlong d η θ ζ k) (hh : d.toCoefficients.beta D = input d η u * k)
      (v : ProfileCol K) (hv : q ⬝ᵥ v = 1) (hvz : ζ ⬝ᵥ v = 0) :
      (q ᵥ* (↑(J⁻¹) : Mat K)) ᵥ* D = 0 := by
    have hm := hz v
    rw [hvz,zero_smul,sub_zero] at hm
    obtain ⟨C,hC,hc⟩ := hm
    have hrel := pair_test d η hn u v D C k hh hc _ hs
    rw [square,vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_comm v q,hv,one_smul,
      dotProduct_comm u q,hqu,zero_smul,zero_vecMul] at hrel
    exact hrel
  by_cases h0 : ξ ⬝ᵥ w = 0
  · exact kill ξ l B h hb w hqw h0
  have hne : q ≠ 0 := by intro eq;rw [eq,zero_dotProduct] at hqw;exact zero_ne_one hqw
  by_cases hpar : ∀ v : ProfileCol K, q ⬝ᵥ v = 0 → ξ ⬝ᵥ v = 0
  · have hdim := finrank_coordinateHyperplane_add_one u (by
      intro hu
      exact hu0 hu)
    rw [Fintype.card_fin] at hdim
    have hle : Submodule.span K {q} < coordinateHyperplane u := by
      apply lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr (by
        change u ⬝ᵥ q = 0;rw [dotProduct_comm,hqu]))
      intro he
      rw [← he,finrank_span_singleton hne] at hdim
      omega
    obtain ⟨r,hr,hnot⟩ := IsConcreteLE.exists_of_lt hle
    have hi : LinearIndependent K ![r,q] := by
      rw [linearIndependent_fin2]
      exact ⟨hne,fun a ha => hnot (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)⟩
    obtain ⟨b,v,hbr,hbq,hvr,hvq⟩ := two_independent_dual_rows r q hi
    rw [dotProduct_comm] at hbr hbq hvr hvq
    obtain ⟨p,hp⟩ := perp_lift d η hn c hf ht θ hw r
    have hpu := hp u
    have hru : r ⬝ᵥ u = 0 := by rw [dotProduct_comm];exact hr
    rw [hru,zero_smul,sub_zero] at hpu
    obtain ⟨D,_,hD⟩ := hpu
    have hzero := kill r p D hp hD v hvq hvr
    have hadd : LiftAlong d η θ (ξ+r) (l+p) := by
      intro a
      rw [mul_add,add_dotProduct,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ (h a) (hp a)
    have hh : d.toCoefficients.beta (B+D) = input d η u * (l+p) := by rw [map_add,hb,hD,mul_add]
    have htot := kill (ξ+r) (l+p) (B+D) hadd hh (v - (ξ ⬝ᵥ v) • b)
      (by simp [dotProduct_sub,dotProduct_smul,hvq,hbq])
      (by simp [add_dotProduct,dotProduct_sub,dotProduct_smul,hpar b hbq,hbr,hvr])
    rwa [vecMul_add,hzero,add_zero] at htot
  push Not at hpar
  obtain ⟨b,hb0,hb'⟩ := hpar
  apply kill ξ l B h hb (w - ((ξ ⬝ᵥ w) / (ξ ⬝ᵥ b)) • b)
  · simp [dotProduct_sub,dotProduct_smul,hqw,hb0]
  · rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hb',sub_self]

#print axioms all_squares
end R21.Joint
