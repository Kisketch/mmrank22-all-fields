import R21.HAffineHeight
import R21.HJetTest
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

noncomputable def outsideTerm (F : Plane A) (j : Fin 21) (t : ProfileCol K) :=
  if F.Z (A.observed j) = 0 then 0
  else F.X (A.observed j) * A.primary j t * F.lastFactor j t / F.firstFactor j t

noncomputable def mixedForm (F : Plane A) (j : Fin 21) : Form K :=
  if F.InMix j then F.Y (A.observed j) • A.primary j else 0

noncomputable def mixedSum (F : Plane A) (g : Fin 21 → K) : Form K :=
  ∑ j, g j • mixedForm F j

noncomputable def outsideSum (F : Plane A) (g : Fin 21 → K) (t : ProfileCol K) :=
  ∑ j, g j * outsideTerm F j t

theorem mixed_at_p (F : Plane A) (j : Fin 21) : mixedForm F j c.first = 0 := by
  unfold mixedForm
  split
  · rename_i h
    by_cases h0 : A.primary j c.first = 0
    · rw [LinearMap.smul_apply,h0,smul_zero]
    exact (h.2.2.1 (F.anchor_plane _ (prim_at_p _ h0)).2).elim
  exact LinearMap.zero_apply _

theorem sum_at_p (F : Plane A) (g : Fin 21 → K) : mixedSum F g c.first = 0 := by
  simp only [mixedSum,LinearMap.sum_apply,LinearMap.smul_apply,mixed_at_p,smul_zero,Finset.sum_const_zero]

theorem order_two (g : Fin 21 → K) : Jet.Second V.P c.first (outsideSum F g) := by
  apply Jet.Second.sum Finset.univ (fun j t => g j * outsideTerm F j t)
  intro j _
  by_cases hz : F.Z (A.observed j) = 0
  · apply Jet.Second.zero.congr
    intro t _
    simp [outsideTerm,hz]
  have hp : A.primary j c.first = 0 := by
    by_contra hn
    exact hz (F.anchor_plane j (prim_at_p _ hn)).1
  have hD : F.firstFactor j c.first ≠ 0 := by rw [(F.base_factors j).1];exact neg_ne_zero.mpr hz
  refine Jet.Second.of_pair _ _ _ (g j * F.X (A.observed j)) hp (F.base_factors j).2 hD ?_
  intro t ht
  rw [outsideTerm,if_neg hz]
  have he := V.factor t ht j (fun h => hD (DFunLike.congr_fun h _))
  field_simp

theorem term_decomp (t) (ht : V.P t) (j : Fin 21) :
    A.offset j t * F.X (A.observed j) =
      V.δ t * (mixedForm F j t + outsideTerm F j t) := by
  by_cases hz : F.Z (A.observed j) = 0
  · rw [outsideTerm,if_pos hz,add_zero,mul_comm (A.offset j t),V.mixed_ratio t ht j hz]
    unfold mixedForm
    split
    · rw [LinearMap.smul_apply,smul_eq_mul,mul_assoc]
    rename_i h
    rw [LinearMap.zero_apply,mul_zero]
    by_cases hy : F.Y (A.observed j) = 0
    · rw [hy,mul_zero,zero_mul]
    by_cases h0 : A.primary j = 0
    · rw [h0,LinearMap.zero_apply,mul_zero]
    have hx : F.X (A.observed j) = 0 := by by_contra hn;exact h ⟨hz,hn,hy,h0⟩
    rw [← V.mixed_ratio t ht j hz,hx,zero_mul]
  have hn : F.firstFactor j c.first ≠ 0 := by rw [(F.base_factors j).1];exact neg_ne_zero.mpr hz
  have hD := V.factor t ht j (fun h => hn (DFunLike.congr_fun h _))
  rw [outsideTerm,if_neg hz,mixedForm,if_neg (fun h => hz h.1),LinearMap.zero_apply,zero_add,
    ← mul_div_assoc,eq_div_iff hD]
  linear_combination F.X (A.observed j) * V.slope t ht j

theorem sum_decomp (t) (ht : V.P t) (g : Fin 21 → K) :
    ∑ j, (A.offset j t * F.X (A.observed j)) * g j =
      V.δ t * (mixedSum F g t + outsideSum F g t) := by
  rw [mixedSum,LinearMap.sum_apply,outsideSum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [V.term_decomp t ht j,LinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms order_two
#print axioms sum_decomp
end Variation
end Plane
end Axes
end R21.Solo
