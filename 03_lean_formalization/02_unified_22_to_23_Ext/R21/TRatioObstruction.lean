import R21.TRatioBasis
import R21.TRatioEqual
set_option autoImplicit false
set_option maxHeartbeats 920000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route
open MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

theorem form_basis (B : Basis (Fin 3) K (ProfileCol K)) (f : Form K) (v : ProfileCol K) :
    f v = B.coord 0 v * f (B 0) + B.coord 1 v * f (B 1) + B.coord 2 v * f (B 2) := by
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg f (expand_basis B v)

theorem ratio_obstruction [Infinite K] (B : Basis (Fin 3) K (ProfileCol K))
    (k : ProfileCol K) (Q L : Form K)
    (hq0 : Q (B 0) ≠ 0) (hq1 : Q (B 1) ≠ 0) (hq2 : Q (B 2) = 0) (hqk : Q k = 0)
    (hl0 : L (B 0) = 0) (hl1 : L (B 1) = 0) (hlk : L k ≠ 0)
    (F G H : Form K) {U : ProfileCol K → Prop} (hd : R21.Joint.Dense U)
    (he : ∀ t, U t → Q t ≠ 0 ∧ L t ≠ 0 ∧ ∃ P R : ProfileCol K,
      t ⬝ᵥ P = 0 ∧ t ⬝ᵥ R = 0 ∧ LinearIndependent K ![P,R] ∧ R ⬝ᵥ B 2 = 0 ∧
      R ⬝ᵥ B 0 ≠ 0 ∧ P ⬝ᵥ B 0 + (R ⬝ᵥ B 0)*F t = 0 ∧
      P ⬝ᵥ B 1 + (R ⬝ᵥ B 1)*G t = 0 ∧ P ⬝ᵥ k + (R ⬝ᵥ k)*H t = 0) : False := by
  obtain ⟨t,_,ht⟩ := hd 1 one_ne_zero
  obtain ⟨hqt,hlt,P,R,hp,hr,hli,h2,_,h0,h1,hk⟩ := he t ht
  have tn : t ≠ 0 := fun h => hqt (by rw [h,map_zero])
  have nc (v) (hv : L v ≠ 0) : B.coord 2 v ≠ 0 := by
    intro hz
    apply hv
    rw [form_basis B L v,hl0,hl1,hz,mul_zero,mul_zero,zero_mul,zero_add,zero_add]
  have hrk : R ⬝ᵥ k ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hk
    obtain ⟨r,h⟩ := two_q_annihilators_detect_line t P R k tn hp hr hli
      (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
    rw [h,map_smul,smul_eq_mul] at hqk
    exact hlk (by rw [h,(mul_eq_zero.mp hqk).resolve_right hqt,zero_smul,map_zero])
  have hq := form_basis B Q k
  rw [hqk,hq2,mul_zero,add_zero] at hq
  have hn (ha : B.coord 0 k = 0) (hb : B.coord 1 k = 0) : False := by
    apply hrk
    simp only [eval_basis B R k,ha,hb,h2,mul_zero,zero_mul,zero_add]
  have ha : B.coord 0 k ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_add] at hq
    exact hn hz ((mul_eq_zero.mp hq.symm).resolve_right hq1)
  have hb : B.coord 1 k ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at hq
    exact ha ((mul_eq_zero.mp hq.symm).resolve_right hq0)
  have hfg : F = G := by
    apply ratio_equal B _ _ _ ha hb (nc _ hlk) _ _ H hd
    intro v hv
    obtain ⟨_,_,p,r,hp',hr',_,hr2,hr0,hF,hG,hH⟩ := he v hv
    rw [dotProduct_comm,eval_basis B p v] at hp'
    rw [dotProduct_comm,eval_basis B r v,hr2,mul_zero,add_zero] at hr'
    rw [eval_basis B p k,eval_basis B r k,hr2,mul_zero,add_zero] at hH
    exact ratio_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr0 hp' hr' hF hG hH
  let w := P + F t • R
  have h0' : w ⬝ᵥ B 0 = 0 := by rwa [show w = P + F t • R from rfl,add_dotProduct,
    smul_dotProduct,smul_eq_mul,mul_comm]
  have h1' : w ⬝ᵥ B 1 = 0 := by
    unfold w
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,mul_comm,hfg,h1]
  have hwt : w ⬝ᵥ t = 0 := by
    unfold w
    rw [dotProduct_comm,dotProduct_add,dotProduct_smul,hp,hr,smul_zero,zero_add]
  rw [eval_basis B w t,h0',h1',mul_zero,mul_zero,zero_add,zero_add] at hwt
  have h2' := (mul_eq_zero.mp hwt).resolve_left (nc t hlt)
  have hw : w = 0 := by
    funext j
    change w j = 0
    have hz := eval_basis B w (Pi.single j 1)
    simpa only [dotProduct_single,mul_one,h0',h1',h2',mul_zero,zero_add] using hz
  exact one_ne_zero (LinearIndependent.pair_iff.mp hli 1 (F t) (by rw [one_smul];exact hw)).1

#print axioms ratio_obstruction
end R21.Pole
