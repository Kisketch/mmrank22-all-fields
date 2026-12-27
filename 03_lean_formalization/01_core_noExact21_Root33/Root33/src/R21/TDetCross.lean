import R21.TColumnDet
import R21.TPoleDetect
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {x T l a y h f : ProfileCol K} {J : (Mat K)ˣ} {ζ : Fin 21 → K}

theorem cross_of_col_det (hp : PairEq d η J a y h f ζ)
    (hn : η ≠ 0) (X Y : ProfileCol K)
    (he : (h ⬝ᵥ X) * (f ⬝ᵥ Y) = (h ⬝ᵥ Y) * (f ⬝ᵥ X)) :
    (X ⨯₃ Y) ⬝ᵥ η = 0 := by
  let q := (f ⬝ᵥ Y) • h + (-(h ⬝ᵥ Y)) • f
  by_cases h0 : q = 0
  · obtain ⟨hf,hh⟩ := LinearIndependent.pair_iff.mp hp.2.2.1 _ _ h0
    obtain ⟨k,hk⟩ := two_q_annihilators_detect_line η h f Y hn hp.1 hp.2.1 hp.2.2.1
      (by rw [dotProduct_comm];exact neg_eq_zero.mp hh) (by rwa [dotProduct_comm])
    rw [hk,map_smul,smul_dotProduct,dotProduct_comm _ η,dot_cross_self,smul_zero]
  have hX : q ⬝ᵥ X = 0 := by
    rw [show q = (f ⬝ᵥ Y) • h + (-(h ⬝ᵥ Y)) • f from rfl,add_dotProduct,
      smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    linear_combination he
  have hY : q ⬝ᵥ Y = 0 := by
    unfold q
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨k,hk⟩ := cross_along X Y q h0 hX hY
  rw [hk,smul_dotProduct,dotProduct_comm q]
  unfold q
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hp.1,hp.2.1,smul_zero,smul_zero,zero_add,smul_zero]

theorem generic_nonzero (hp : PairEq d η J a y h f ζ) (hn : η ≠ 0)
    (X v : ProfileCol K) (hX : X ≠ 0) (hv : v ⬝ᵥ X = 0) (hη : v ⬝ᵥ η ≠ 0) :
    ¬ (h ⬝ᵥ X = 0 ∧ f ⬝ᵥ X = 0) := by
  rintro ⟨hh,hf⟩
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η h f X hn hp.1 hp.2.1 hp.2.2.1
    (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  rw [hr,dotProduct_smul,smul_eq_mul] at hv
  exact hX (by rw [hr,(mul_eq_zero.mp hv).resolve_right hη,zero_smul])

#print axioms cross_of_col_det
#print axioms generic_nonzero
end R21.Pole
