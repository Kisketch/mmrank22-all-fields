import R21.GDScalar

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

theorem misses (A : Coords d c e ξ i j) : ∃ t, t ≠ (0 : ProfileCol K) ∧ S (A := A) t = 0 ∧ A.N t = 0 := by
  obtain ⟨t,ht,h1,h2⟩ := separate_two (A.s ᵥ* d.U ξ) (A.g ᵥ* d.U ξ)
  rw [dotProduct_comm,← dotProduct_mulVec] at h1 h2
  change A.L t = 0 at h1
  change A.N t = 0 at h2
  exact ⟨t,ht,by rw [S,LinearMap.add_apply,h1,h2,add_zero],h2⟩

theorem linearize {m n : Fin 21} (hm : b.Mix m) (hn : b.Mix n)
    (he : b.param m ≠ b.param n) : ∃ P, b.IsSlope P := by
  obtain ⟨κ,hκ,hh⟩ := b.full_secant hm hn he
  have hG : b.G m n ≠ 0 := by
    intro hz
    obtain ⟨t,ht,h1,h2⟩ := misses (A := A)
    apply smul_ne_zero hκ ht
    funext i
    have hr := (((Regular.lin (S (A := A))).mul (Regular.const (b.U m n i))).sub
      ((Regular.lin A.N).mul (Regular.const (b.B m n i)))).sub ((Regular.const κ).mul (Regular.coord i))
    have h0 := hr.everywhere (P := b.Wide) b.wide (by
      intro v hv
      have h := hh v hv
      rw [hz,smul_zero,sub_zero] at h
      exact sub_eq_zero.mpr (congrFun h i)) t
    simp only [h1,h2,zero_mul,sub_zero,zero_sub,neg_eq_zero] at h0
    exact h0
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ hG
  refine ⟨b.evalRow m n v - κ • (dotProductBilin K K v),?_⟩
  intro p hp
  obtain ⟨t,hp',ht⟩ := b.wide p hp
  refine ⟨t,hp',ht.1,?_⟩
  have h0 := congrArg (fun u => v ⬝ᵥ u) (hh t ht)
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    hv,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at h0
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,b.row_eq]
  change _ = _ - κ * (v ⬝ᵥ t)
  linear_combination -h0

theorem exact_secant {P : Form K} (hp : b.IsSlope P) {m n : Fin 21}
    (hm : b.Mix m) (hn : b.Mix n) (he : b.param m ≠ b.param n) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ t,
      S (A := A) t • b.U m n - A.N t • b.B m n - P t • b.G m n = κ • t := by
  obtain ⟨κ,hκ,hh⟩ := b.full_secant hm hn he
  have hd : R21.Joint.Dense (fun η => b.Wide η ∧ b.slope η = P η) := by
    have h0 : dotProductBilin K K e.last ≠ 0 := by
      obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ e.last_ne_zero
      intro hz
      have h : e.last ⬝ᵥ v = 0 := DFunLike.congr_fun hz _
      rw [dotProduct_comm,hv] at h
      exact one_ne_zero h
    intro q hq
    obtain ⟨η,hη,⟨hg,he'⟩,hz⟩ := dense_avoid hp _ h0 q hq
    exact ⟨η,hη,⟨hg,hz⟩,he'⟩
  refine ⟨κ,hκ,?_⟩
  intro t
  funext i
  have hr := ((((Regular.lin (S (A := A))).mul (Regular.const (b.U m n i))).sub
    ((Regular.lin A.N).mul (Regular.const (b.B m n i)))).sub
    ((Regular.lin P).mul (Regular.const (b.G m n i)))).sub ((Regular.const κ).mul (Regular.coord i))
  refine sub_eq_zero.mp (hr.everywhere (P := fun η => b.Wide η ∧ b.slope η = P η) hd ?_ t)
  intro η h
  have hh' := hh η h.1
  rw [h.2] at hh'
  exact sub_eq_zero.mpr (congrFun hh' i)

end Axes
end Chart
end Coords
end R21.GD

