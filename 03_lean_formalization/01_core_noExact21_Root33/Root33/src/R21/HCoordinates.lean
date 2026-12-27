import R21.HRatioAll
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

structure Plane (A : Axes d c e ξ i) where
  k : Fin 21
  z : ProfileCol K
  B : Basis (Fin 3) K (ProfileCol K)
  hk : k = A.r ∨ k = A.t
  h0 : B 0 = c.first
  h1 : B 1 = A.observed k
  hz : d.V i *ᵥ z = 0
  hj : d.V A.j *ᵥ z ≠ 0
  ht : d.V A.k *ᵥ z ≠ 0

namespace Plane
variable (F : Plane A)
noncomputable abbrev X := F.B.coord 0
noncomputable abbrev Y := F.B.coord 1
noncomputable abbrev Z := F.B.coord 2

def At (p : MvPolynomial (Fin 3) K) (t : ProfileCol K) : Prop :=
  OpenAt p t ∧ A.Good t ∧ F.Z t ≠ 0 ∧
    ∃ (H : Data d c e ξ i t) (E : Relations A H), E.R ⬝ᵥ F.B 1 = 0 ∧
      (∃ r s : K, r ≠ 0 ∧ s ≠ 0 ∧ H.secondAxis = r • F.z + s • A.x) ∧
      E.delta F.B ≠ 0 ∧
      ∀ j, A.offset j t * (F.X (A.observed j) * F.Z t - F.Z (A.observed j) * F.X t) =
        E.delta F.B * A.primary j t *
        (F.Y (A.observed j) * F.Z t - F.Z (A.observed j) * F.Y t)

theorem realize {p : MvPolynomial (Fin 3) K} (h : A.Projection p) :
    ∃ F : Plane A, R21.Joint.Dense (F.At p) := by
  obtain ⟨k,z,hk,hi,hz,hj,ht,hd⟩ := h
  obtain ⟨B,h0,h1⟩ := complete_basis _ _ hi
  let F : Plane A := ⟨k,z,B,hk,h0,h1,hz,hj,ht⟩
  have hZ : F.Z ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun he (B 2)
    change B.coord 2 (B 2) = 0 at hh
    simp [Basis.coord_apply] at hh
  refine ⟨F,?_⟩
  intro q hq
  obtain ⟨t,hq',⟨hp,hg,H,E,hr,_,hs⟩,hne⟩ := dense_avoid hd _ hZ q hq
  have hh : E.R ⬝ᵥ B 1 = 0 := by rw [h1];exact hr
  exact ⟨t,hq',hp,hg,hne,H,E,hh,hs,E.delta_ne B h0 hg hne,E.ratio_all B h0 hg hh⟩

variable [Infinite K]

theorem test_sum (t w : ProfileCol K) (g : Form K) :
    ∑ j, ((w ⬝ᵥ (d.U j *ᵥ t)) * g (A.observed j)) • d.W j = g t • vecMulVec A.x w := by
  obtain ⟨v,hv⟩ := Samples.form_vector g
  have he : vecMulVec A.x v * vecMulVec t w =
      ∑ j, (trace (d.U j * vecMulVec t w) * trace (d.V j * vecMulVec A.x v)) • d.W j :=
    d.exact_formula _ _
  rw [vecMulVec_mul_vecMulVec,vecMulVec_smul,← hv] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,dotProduct_comm _ w,
    dotProduct_comm _ v,← hv]

theorem off_exists :
    ∃ j, F.Z (A.observed j) ≠ 0 ∧ A.primary j ≠ 0 := by
  by_contra! h
  have hh := test_sum (A := A) (F.B 2) c.last F.Z
  rw [show F.Z (F.B 2) = 1 by simp [Z,Basis.coord_apply],one_smul] at hh
  refine ((outerProduct_eq_zero_iff A.x c.last).mp ?_).elim A.hx c.last_ne_zero
  rw [← hh]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hz : F.Z (A.observed j) = 0
  · rw [hz,mul_zero,zero_smul]
  have h0 : c.last ⬝ᵥ (d.U j *ᵥ F.B 2) = 0 := DFunLike.congr_fun (h j hz) _
  rw [h0,zero_mul,zero_smul]

#print axioms realize
#print axioms test_sum
#print axioms off_exists
end Plane
end Axes
end R21.Solo
