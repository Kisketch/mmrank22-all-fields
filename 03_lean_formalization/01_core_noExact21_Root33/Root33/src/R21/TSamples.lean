import R21.TAction
import R21.TRegular
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

structure Samples (b : Family d) where
  P : ProfileCol K → Prop
  hd : R21.Joint.Dense P
  L : ProfileCol K → Mat K
  F : ProfileCol K → ProfileCol K
  z : ProfileCol K → Fin 21 → K
  hv : ∀ t, P t → b.Valid t (L t) (F t) (z t)
  hP : ∀ t, P t → PoleAt d t b.p b.x b.T b.l b.Y b.r
  β : ProfileCol K
  ρ : ProfileCol K
  hb : b.l ⬝ᵥ β = 1
  hr : ρ ⬝ᵥ b.x = 1

namespace Samples
variable {b : Family d}

theorem exists_data (b : Family d) : Nonempty (Samples b) := by
  obtain ⟨L,F,z,hd⟩ := b.choose_data
  obtain ⟨β,hb⟩ := exists_dotProduct_eq_one _ b.hl
  obtain ⟨ρ,hr⟩ := exists_dotProduct_eq_one b.x (b.hxt.ne_zero 0)
  exact ⟨⟨_,hd,L,F,z,fun _ h => h.2,fun _ h => h.1,β,ρ,(dotProduct_comm _ _).trans hb,hr⟩⟩

variable (S : Samples b)

noncomputable abbrev fp (t : ProfileCol K) := S.F t ⬝ᵥ b.p
noncomputable abbrev coeff (i : Fin 21) := S.ρ ⬝ᵥ (d.W i *ᵥ S.β)
noncomputable abbrev term (w : ProfileCol K) (i : Fin 21) (t : ProfileCol K) :=
  b.row i b.p * ((w ⬝ᵥ (d.U i *ᵥ t)) * S.z t i) * S.coeff i

theorem reconstruct (t : ProfileCol K) (ht : S.P t) (w u : ProfileCol K) :
    b.action t (S.L t) (S.F t) w *ᵥ u =
      ∑ i, (b.row i u * ((w ⬝ᵥ (d.U i *ᵥ t)) * S.z t i)) • (d.W i *ᵥ S.β) := by
  have hh := congrArg (fun C : Mat K => C *ᵥ S.β) ((S.hv t ht).rebuild w u)
  rw [vecMulVec_mulVec,op_smul_eq_smul,S.hb,one_smul,Matrix.sum_mulVec] at hh
  simpa only [smul_mulVec] using hh

theorem expansion (t : ProfileCol K) (ht : S.P t) (w : ProfileCol K) :
    readForm b.Y w t * S.fp t = ∑ i, S.term w i t := by
  have hh := congrArg (fun v => S.ρ ⬝ᵥ v) (S.reconstruct t ht w b.p)
  rw [Family.action_p,dotProduct_smul,S.hr,smul_eq_mul,mul_one,dotProduct_sum] at hh
  simp only [dotProduct_smul,smul_eq_mul] at hh
  exact hh

theorem term_eq (w : ProfileCol K) (i : Fin 21) (t : ProfileCol K) (ht : S.P t) :
    b.row i t * S.term w i t =
      b.row i b.p * ((w ⬝ᵥ (d.U i *ᵥ t)) * b.height i t) * S.coeff i := by
  unfold term
  rw [← (S.hv t ht).weight i]
  ring

#print axioms exists_data
#print axioms reconstruct
#print axioms expansion
#print axioms term_eq
end Samples
end R21.Pole
