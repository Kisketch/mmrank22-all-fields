import R21.HRaw
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def Avoids (η : ProfileCol K) (U : Mat K) := η ∉ U.mulVecLin.range

theorem perp_open (M : Submodule K (ProfileCol K)) (hM : M ≠ ⊤) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ t, OpenAt q t → t ∉ M := by
  obtain ⟨v,_,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hM)
  obtain ⟨φ,hn,hφ⟩ := M.exists_dual_map_eq_bot_of_notMem hv inferInstance
  refine ⟨poly φ,?_,?_⟩
  · intro h
    have hh := congrArg (MvPolynomial.eval v) h
    rw [poly_eval,map_zero] at hh
    exact hn hh
  intro t ht hm
  unfold OpenAt at ht
  rw [poly_eval] at ht
  have h : φ t ∈ M.map φ := ⟨t,hm,rfl⟩
  rw [hφ,Submodule.mem_bot] at h
  exact ht h

theorem matrix_avoid (U : Mat K) (x : ProfileCol K) (hx : x ≠ 0) (hU : U *ᵥ x = 0) :
    ∃ q : MvPolynomial (Fin 3) K, q ≠ 0 ∧ ∀ t, OpenAt q t → Avoids t U := by
  apply perp_open
  intro h
  have hin := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
  exact hx (hin (show U.mulVecLin x = U.mulVecLin 0 by rw [map_zero];exact hU))

theorem diff_zero (A : Mat K) (h : Avoids η A)
    (h₁ h₂ : ProfileCol K) (hn : η ≠ 0) (hh : η ⬝ᵥ h₁ = 0) (hf : η ⬝ᵥ h₂ = 0)
    (hi : LinearIndependent K ![h₁,h₂]) (w : ProfileCol K)
    (h1 : h₁ ⬝ᵥ (A *ᵥ w) = 0) (h2 : h₂ ⬝ᵥ (A *ᵥ w) = 0) : A *ᵥ w = 0 := by
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η h₁ h₂ (A *ᵥ w) hn hh hf hi
    (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  by_cases hz : r = 0
  · rwa [hz,zero_smul] at hr
  apply (h _).elim
  exact ⟨r⁻¹ • w,by change A *ᵥ (r⁻¹ • w) = η;rw [mulVec_smul,hr,inv_smul_smul₀ hz]⟩

theorem quotient_independent (r s : ProfileCol K)
    (η : ProfileCol K) (ht : (r ⨯₃ s) ⬝ᵥ η ≠ 0)
    (R : ProfileCol K) (hR : R ≠ 0) (hη : η ⬝ᵥ R = 0)
    (hz : R ⬝ᵥ r = 0) : R ⬝ᵥ s ≠ 0 := by
  intro h
  obtain ⟨q,hq⟩ := cross_along r s R hR hz h
  exact ht (by rw [hq,dotProduct_comm,dotProduct_smul,hη,smul_zero])

#print axioms matrix_avoid
#print axioms diff_zero
end R21.Solo
