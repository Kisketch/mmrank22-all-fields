import R21.TPoleFamily
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

namespace Family

noncomputable abbrev row (b : Family d) (i : Fin 21) := readForm (d.U i) b.l
noncomputable abbrev height (b : Family d) (i : Fin 21) : Form K :=
  (dotProductBilin K K (d.V i *ᵥ b.T)).comp (crossProduct b.p)

def Valid (b : Family d) (t : ProfileCol K) (L : Mat K) (F : ProfileCol K) (z : Fin 21 → K) : Prop :=
  L *ᵥ b.l = b.T ∧ F ⬝ᵥ t = 0 ∧ F ⬝ᵥ b.p ≠ 0 ∧
  ∀ i u, (b.p ⨯₃ t) ⬝ᵥ (d.V i *ᵥ (L *ᵥ u)) +
    ((b.Y *ᵥ t) ⬝ᵥ u) * (F ⬝ᵥ (d.V i *ᵥ b.x)) = (u ⬝ᵥ (d.U i *ᵥ t)) * z i

theorem choose_data (b : Family d) :
    ∃ (L : ProfileCol K → Mat K) (F : ProfileCol K → ProfileCol K)
      (z : ProfileCol K → Fin 21 → K), R21.Joint.Dense
      (fun t => PoleAt d t b.p b.x b.T b.l b.Y b.r ∧ b.Valid t (L t) (F t) (z t)) := by
  have h : ∀ t, ∃ M g u, PoleAt d t b.p b.x b.T b.l b.Y b.r → b.Valid t M g u := by
    intro t
    by_cases ht : PoleAt d t b.p b.x b.T b.l b.Y b.r
    · obtain ⟨L,F,z,hall⟩ := ht.1
      exact ⟨L,F,z,fun _ => hall⟩
    exact ⟨0,0,0,fun h' => (ht h').elim⟩
  choose L F z hz using h
  refine ⟨L,F,z,?_⟩
  intro p hp
  obtain ⟨t,ht,hh⟩ := b.dense p hp
  exact ⟨t,ht,hh,hz t hh⟩

variable {b : Family d} {t : ProfileCol K} {L : Mat K} {F : ProfileCol K} {z : Fin 21 → K}

theorem Valid.weight (h : b.Valid t L F z) (i : Fin 21) :
    b.row i t * z i = b.height i t := by
  have hh := h.2.2.2 i b.l
  have hy : (b.Y *ᵥ t) ⬝ᵥ b.l = 0 := by
    rw [dotProduct_comm,dotProduct_mulVec,b.hkill,zero_dotProduct]
  rw [h.1,hy,zero_mul,add_zero,dotProduct_comm (b.p ⨯₃ t)] at hh
  exact hh.symm

noncomputable def action (b : Family d) (t : ProfileCol K) (L : Mat K) (F w : ProfileCol K) :=
  vecMulVec (L *ᵥ w) (b.p ⨯₃ t) + ((b.Y *ᵥ t) ⬝ᵥ w) • vecMulVec b.x F

theorem Valid.coordinate (h : b.Valid t L F z) (w : ProfileCol K) (i : Fin 21) :
    trace (d.V i * b.action t L F w) = (w ⬝ᵥ (d.U i *ᵥ t)) * z i := by
  rw [action,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,
    mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ (b.p ⨯₃ t),dotProduct_comm _ F]
  exact h.2.2.2 i w

theorem Valid.rebuild (h : b.Valid t L F z) (w u : ProfileCol K) :
    vecMulVec (b.action t L F w *ᵥ u) b.l =
      ∑ i, (b.row i u * ((w ⬝ᵥ (d.U i *ᵥ t)) * z i)) • d.W i := by
  rw [← mul_vecMulVec,d.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.coordinate,mul_vecMulVec,trace_vecMulVec,dotProduct_comm _ b.l]
  rfl

theorem action_p (b : Family d) (t w : ProfileCol K) (L : Mat K) (F : ProfileCol K) :
    b.action t L F w *ᵥ b.p = ((w ⬝ᵥ (b.Y *ᵥ t)) * (F ⬝ᵥ b.p)) • b.x := by
  rw [action,add_mulVec,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
    op_smul_eq_smul,op_smul_eq_smul,dotProduct_comm _ b.p,dot_self_cross,zero_smul,
    zero_add,smul_smul,dotProduct_comm w]

#print axioms choose_data
#print axioms Valid.weight
#print axioms Valid.rebuild
#print axioms action_p
end Family
end R21.Pole
