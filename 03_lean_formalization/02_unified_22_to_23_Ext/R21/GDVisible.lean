import R21.GDTwin

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

namespace Chart
variable {A : Coords d c e ξ i j} (C : Chart A)

namespace Axes
variable {C : Chart A} (b : Axes C)

variable [IsAlgClosed K]
theorem isolate {P : Form K} (hp : b.IsSlope P) {m : Fin 21} (hm : b.Mix m)
    (s : K) (hs : b.param m ≠ s) (hall : ∀ k, b.Mix k → k ≠ m → b.param k = s)
    (v g : ProfileCol K) (hx : g ⬝ᵥ C.x = 0) (ht : g ⬝ᵥ e.first = 0) :
    trace (d.W m * vecMulVec v g) = 0 := by
  let f := b.α - s • b.β
  have he := moment (C := C) (vecMulVec v g) c.first A.l f
  rw [vecMulVec_mulVec,op_smul_eq_smul,hx,zero_smul,dotProduct_zero,mul_zero,
    Finset.sum_eq_single m] at he
  · have h0 : f ⬝ᵥ C.V m ≠ 0 := by
      rw [show f = b.α - s • b.β from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul]
      intro hh
      apply hs
      exact (div_eq_iff hm.1.2.1).mpr (sub_eq_zero.mp hh)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hm.1.2.2)).resolve_left h0
  · intro k _ hne
    by_cases hk : C.E k c.first = 0
    · exact mul_eq_zero_of_right _ hk
    by_cases h0 : C.V k = 0
    · rw [h0,dotProduct_zero,zero_mul,zero_mul]
    have hr := b.only_ray hp k hk h0
    by_cases hz : b.param k = 0
    · rw [b.zero_param hr hz,r_trace A _ _ ht,mul_zero,zero_mul]
    have h1 := (div_eq_iff hr.2.1).mp (hall k ⟨hr,hz⟩ hne)
    have h2 : f ⬝ᵥ C.V k = 0 := by
      rw [show f = b.α - s • b.β from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul]
      exact sub_eq_zero.mpr h1
    rw [h2,zero_mul,zero_mul]
  simp

theorem visible {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n)
    (he : b.param m ≠ b.param n) (v g : ProfileCol K) (hx : g ⬝ᵥ C.x = 0)
    (ht : g ⬝ᵥ e.first = 0) (k : Fin 21)
    (hk : C.E k c.first ≠ 0) (hv : C.V k ≠ 0) :
    trace (d.W k * vecMulVec v g) = 0 := by
  obtain ⟨P,hp⟩ := b.linearize hm hn he
  have hr := b.only_ray hp k hk hv
  by_cases hz : b.param k = 0
  · rw [b.zero_param hr hz]
    exact r_trace A _ _ ht
  have hall := b.at_most_two hp hm hn he
  rcases hall k ⟨hr,hz⟩ with rfl|rfl
  · exact b.isolate hp hm _ he (fun z hz hne => congrArg b.param ((hall z hz).resolve_left hne)) v g hx ht
  exact b.isolate hp hn _ he.symm (fun z hz hne => congrArg b.param ((hall z hz).resolve_right hne)) v g hx ht

end Axes
end Chart
end Coords
end R21.GD

