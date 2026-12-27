import R21.TBranches
set_option autoImplicit false
set_option maxHeartbeats 780000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route MvPolynomial
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K]

noncomputable def readForm (R : Mat K) (l : ProfileCol K) : Form K :=
  (dotProductBilin K K l).comp R.mulVecLin

theorem balance (d : Alg21 K) (l r g b : ProfileCol K) (hlb : l ⬝ᵥ b = 0)
    (hrb : r ⬝ᵥ b = 1) (A B : Form K) (t u : ProfileCol K)
    (z : Fin 21 → K) (R : Mat K) (ht : R *ᵥ t = 0)
    (hz : ∀ i, d.toCoefficients.beta R i = z i * (l ⬝ᵥ (d.U i *ᵥ t))) :
    (∑ i, z i * tangent A B (readForm (d.U i) l) (readForm (d.U i) r) u t *
      ((l ⬝ᵥ (d.U i *ᵥ t)) * (g ⬝ᵥ (d.W i *ᵥ b)))) = -(B t * (g ⬝ᵥ (R *ᵥ u))) := by
  let T := vecMulVec u (A t • l - B t • r) - B u • vecMulVec t r
  have he (i) : d.toCoefficients.alpha T i =
      tangent A B (readForm (d.U i) l) (readForm (d.U i) r) u t := by
    change trace (d.U i * T) = A t * (l ⬝ᵥ (d.U i *ᵥ u)) -
      B t * (r ⬝ᵥ (d.U i *ᵥ u)) - B u * (r ⬝ᵥ (d.U i *ᵥ t))
    unfold T
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,mul_vecMulVec,mul_vecMulVec,
      trace_vecMulVec,trace_vecMulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul]
    simp only [smul_eq_mul,dotProduct_comm]
  have ht' : g ⬝ᵥ ((R*T) *ᵥ b) = -(B t * (g ⬝ᵥ (R *ᵥ u))) := by
    unfold T
    rw [← mulVec_mulVec,sub_mulVec,smul_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,
      op_smul_eq_smul,op_smul_eq_smul,sub_dotProduct,smul_dotProduct,smul_dotProduct,
      hlb,hrb,smul_zero,smul_eq_mul,mul_one,zero_sub,one_smul,mulVec_sub,mulVec_smul,
      mulVec_smul,ht,smul_zero,sub_zero,dotProduct_smul,smul_eq_mul,neg_mul]
  rw [← ht',d.exact_formula]
  change _ = g ⬝ᵥ ((∑ i, (d.toCoefficients.alpha T i * d.toCoefficients.beta R i) • d.W i) *ᵥ b)
  rw [Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,he,hz]
  ring

theorem exclude_normalized [Infinite K] (d : Alg21 K) (l r g b e : ProfileCol K)
    (hlb : l ⬝ᵥ b = 0) (hrb : r ⬝ᵥ b = 1) (A B : Form K) (p u : ProfileCol K)
    (hp : A p ≠ 0) (hu : A u = 0)
    (hb : OnPlane A (poly B)) (H : ProfileCol K →ₗ[K] ProfileCol K)
    (hh : OnPlane A (poly ((dotProductBilin K K u).comp H)))
    (P : ProfileCol K → Prop) (hd : R21.Joint.Dense P)
    (hw : ∀ t, P t → ∃ (z : Fin 21 → K) (R : Mat K),
      R *ᵥ t = 0 ∧
      (∀ i, d.toCoefficients.beta R i = z i * (l ⬝ᵥ (d.U i *ᵥ t))) ∧
      A t * (g ⬝ᵥ (R *ᵥ u)) = H t ⬝ᵥ u ∧
      ∀ i, z i * ((A t • l - B t • r) ⬝ᵥ (d.U i *ᵥ t)) = H t ⬝ᵥ (d.V i *ᵥ e)) :
    False := by
  let X := fun i => readForm (d.U i) l
  let Y := fun i => readForm (d.U i) r
  let F := fun i => poly ((dotProductBilin K K (d.V i *ᵥ e)).comp H)
  let G := fun i => poly (X i) * C (g ⬝ᵥ (d.W i *ᵥ b))
  let Q := poly B * poly ((dotProductBilin K K u).comp H)
  have hq : OnPlane A (-Q) := by
    obtain ⟨t,ht,hne⟩ := plane_product hb hh
    exact ⟨t,ht,by rw [map_neg];exact neg_ne_zero.mpr hne⟩
  apply no_pole A B X Y p u hp hu hb F G (-Q) hq P hd
  intro t ht
  obtain ⟨z,R,hr,hz,hu',he⟩ := hw t ht
  refine ⟨z,?_,?_⟩
  · intro i
    unfold F
    rw [poly_eval]
    have h := he i
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      dotProduct_comm (H t)] at h
    exact h
  · simp only [G,Q,map_neg,map_mul,poly_eval,eval_C]
    change A t * (∑ i, z i * tangent A B (readForm (d.U i) l) (readForm (d.U i) r) u t *
      ((l ⬝ᵥ (d.U i *ᵥ t)) * (g ⬝ᵥ (d.W i *ᵥ b)))) = -(B t * (u ⬝ᵥ H t))
    rw [balance d l r g b hlb hrb A B t u z R hr hz,dotProduct_comm u,← hu']
    ring

#print axioms balance
#print axioms exclude_normalized
end R21.Pole
