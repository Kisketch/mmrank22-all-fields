import R21.SquareDifferentialPolynomial
import R21.SquareDifferentialBlockExtension
import Mathlib.Tactic.FinCases
set_option autoImplicit false


open Matrix Polynomial
open scoped BigOperators

namespace SquareDifferentialSixCoordinates

set_option maxHeartbeats 2000000

/-- Six unordered pairs in Fin 3, with diagonal entries appearing once. -/
def pairIndex (a b : Fin 3) : Fin 6 :=
  if a = 0 ∧ b = 0 then 0 else
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else
  if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2 else
  if a = 1 ∧ b = 1 then 3 else
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 4 else 5

theorem pairIndex_symmetric (a b : Fin 3) : pairIndex a b = pairIndex b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem pairIndex_surjective : Function.Surjective pairIndex.uncurry := by
  intro j
  fin_cases j <;> first
    | exact ⟨(0,0), rfl⟩ | exact ⟨(0,1), rfl⟩ | exact ⟨(0,2), rfl⟩
    | exact ⟨(1,1), rfl⟩ | exact ⟨(1,2), rfl⟩ | exact ⟨(2,2), rfl⟩


theorem pairIndex_upper_surjective (j : Fin 6) :
    ∃ a b : Fin 3, a ≤ b ∧ pairIndex a b = j := by
  fin_cases j <;> first
    | exact ⟨0,0,by decide,rfl⟩ | exact ⟨0,1,by decide,rfl⟩
    | exact ⟨0,2,by decide,rfl⟩ | exact ⟨1,1,by decide,rfl⟩
    | exact ⟨1,2,by decide,rfl⟩ | exact ⟨2,2,by decide,rfl⟩

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- One monomial for each upper-triangular pair, in every characteristic. -/
noncomputable def evaluationColumn (encode : Fin 3 → Fin 3 → J)
    (v : Fin 3 → K[X]) (j : J) : K[X] :=
  ∑ a, ∑ b, if a ≤ b ∧ encode a b = j then v a * v b else 0

/-- The six columns are the coefficients of the triangular quadratic form. -/
theorem evaluationColumn_contract (encode : Fin 3 → Fin 3 → J)
    (v : Fin 3 → K[X]) (p : J → K[X]) :
    (∑ j, evaluationColumn encode v j * p j) =
      ∑ a, ∑ b, (if a ≤ b then p (encode a b) else 0) * v a * v b := by
  classical
  simp only [evaluationColumn, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a ≤ b
  · simp [hab, ite_mul, eq_comm, mul_comm, mul_left_comm, mul_assoc]
  · simp [hab]

section BlockBridge

variable {R F T X : Type*} [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]

/-- Block matrices are taken from the actual six-coordinate evaluation rows. -/
noncomputable def evalBlock (split : Fin 6 ≃ R ⊕ F)
    (jet : X → T → Fin 3 → K[X]) (x : X) (t : T) : (R ⊕ F) → K[X] :=
  evaluationColumn (fun a b => split (pairIndex a b)) (jet x t)

/-- The block-extension theorem supplies one polynomial for every one of the
    six triangular monomial coefficients, and its equations are the full quadratic reads. -/
theorem six_coordinates_from_block_minors
    (split : Fin 6 ≃ R ⊕ F) (jet : X → T → Fin 3 → K[X]) (pivot : R → T)
    (qp : R → K) (qfree : F → K) (δ : K) (hδ : δ ≠ 0)
    (det_at_zero : ∀ x,
      eval 0 (Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inl s)).det = δ)
    (base_eq : ∀ x,
      ((Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inl s)).map (eval 0)).mulVec qp +
      ((Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inr s)).map (eval 0)).mulVec qfree = 0)
    (bordered : ∀ x t,
      (Matrix.fromBlocks
        (Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inl s))
        (show Matrix R Unit K[X] from fun r _ =>
          SquareDifferentialBlockExtension.aggregate
            (Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inr s)) qfree r)
        (show Matrix Unit R K[X] from fun _ r => evalBlock split jet x t (Sum.inl r))
        (show Matrix Unit Unit K[X] from fun _ _ =>
          SquareDifferentialBlockExtension.aggregate
            (Matrix.of fun t s => evalBlock split jet x t (Sum.inr s)) qfree t)).det = 0) :
    ∃ p : X → Fin 6 → K[X],
      (∀ x t, ∑ a, ∑ b, (if a ≤ b then p x (pairIndex a b) else 0) * jet x t a * jet x t b = 0) ∧
      (∀ x j, eval 0 (p x j) = Sum.elim qp qfree (split j)) := by
  classical
  obtain ⟨p, f, _, rows, hp, hf⟩ :=
    SquareDifferentialBlockExtension.normalized_block_extension
      (fun x => Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inl s))
      (fun x => Matrix.of fun r s => evalBlock split jet x (pivot r) (Sum.inr s))
      (fun x => Matrix.of fun t r => evalBlock split jet x t (Sum.inl r))
      (fun x => Matrix.of fun t s => evalBlock split jet x t (Sum.inr s))
      qp qfree δ hδ det_at_zero base_eq bordered
  refine ⟨fun x j => Sum.elim (p x) (f x) (split j), ?_, ?_⟩
  · intro x t
    have heval := evaluationColumn_contract (fun a b => split (pairIndex a b))
      (jet x t) (Sum.elim (p x) (f x))
    rw [← heval]
    rw [Fintype.sum_sum_type]
    exact rows x t
  · intro x j
    cases hj : split j with
    | inl r => simpa [hj] using hp x r
    | inr s => simpa [hj] using hf x s

end BlockBridge

section ActualAlgorithm

variable {Q S I R F T : Type*} [Fintype Q] [Fintype S] [Fintype I]
  [DecidableEq Q] [Nonempty S] [Fintype R] [Fintype F] [DecidableEq R] [DecidableEq F]

/-- The actual first read at eta plus the actual coordinate-direction read. -/
noncomputable def actualJet (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (η : Q → K) (label : T → I) (ξ : Q) (t : T) (a : Fin 3) : K[X] :=
  C (SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) (label t)) +
    C (trace (alg.U (label t) * Matrix.single ξ a (1 : K))) * X

/-- A support row of the true square-evaluation matrix in the chosen split. -/
noncomputable def actualEval (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (η : Q → K) (label : T → I) (split : Fin 6 ≃ R ⊕ F)
    (ξ : Q) (t : T) : R ⊕ F → K[X] :=
  evalBlock split (actualJet alg η label) ξ t

/-- The actual square-evaluation minors imply that every upper-triangular
    basepoint kernel coefficient vanishes.  Generic rank must still supply
    the displayed fixed-pivot and bordered-minor hypotheses. -/
theorem actual_square_kernel_zero_from_minors [IsAlgClosed K]
    (alg : MMRank.ExactAlgorithm K (Fin 3) Q S I)
    (h : alg.NormalizedHyperplaneCore) (η : Q → K)
    (hη : η ≠ 0) (hF : h.F = MMRank.coordinateHyperplane η)
    (z : I → K)
    (hz : z ∈ MMRank.conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) (z_nonzero : z ≠ 0)

    (label : T → I) (cover : ∀ i, z i ≠ 0 → ∃ t, label t = i)
    (split : Fin 6 ≃ R ⊕ F) (pivot : R → T)
    (qp : R → K) (qfree : F → K) (δ : K) (hδ : δ ≠ 0)
    (det_at_zero : ∀ ξ,
      eval 0 (Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inl s)).det = δ)
    (base_eq : ∀ ξ,
      ((Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inl s)).map (eval 0)).mulVec qp +
      ((Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inr s)).map (eval 0)).mulVec qfree = 0)
    (bordered : ∀ ξ t,
      (Matrix.fromBlocks
        (Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inl s))
        (show Matrix R Unit K[X] from fun r _ =>
          SquareDifferentialBlockExtension.aggregate
            (Matrix.of fun r s => actualEval alg η label split ξ (pivot r) (Sum.inr s)) qfree r)
        (show Matrix Unit R K[X] from fun _ r => actualEval alg η label split ξ t (Sum.inl r))
        (show Matrix Unit Unit K[X] from fun _ _ =>
          SquareDifferentialBlockExtension.aggregate
            (Matrix.of fun t s => actualEval alg η label split ξ t (Sum.inr s)) qfree t)).det = 0) :
    (∀ r, qp r = 0) ∧ (∀ s, qfree s = 0) := by
  classical
  obtain ⟨p, hrows, hbase⟩ := six_coordinates_from_block_minors split
    (actualJet alg η label) pivot qp qfree δ hδ det_at_zero base_eq bordered
  let q : Fin 3 → Fin 3 → K := fun a b =>
    if a ≤ b then Sum.elim qp qfree (split (pairIndex a b)) else 0
  let P : Q → Fin 3 → Fin 3 → K[X] := fun ξ a b =>
    if a ≤ b then p ξ (pairIndex a b) else 0
  have htri : ∀ a b, b < a → q a b = 0 := by
    intro a b hab
    simp [q, not_le_of_gt hab]
  have hconstant : ∀ ξ a b, (P ξ a b).coeff 0 = q a b := by
    intro ξ a b
    by_cases hab : a ≤ b
    · simpa [P, q, hab, coeff_zero_eq_eval_zero] using hbase ξ (pairIndex a b)
    · simp [P, q, hab]
  have hid : ∀ ξ i, z i ≠ 0 →
      ∑ a, ∑ b, P ξ a b *
        (C (SquareDifferentialFirstRead.firstRead alg η (Pi.single a 1) i) +
          C (trace (alg.U i * Matrix.single ξ a (1 : K))) * X) *
        (C (SquareDifferentialFirstRead.firstRead alg η (Pi.single b 1) i) +
          C (trace (alg.U i * Matrix.single ξ b (1 : K))) * X) = 0 := by
    intro ξ i hi
    obtain ⟨t, ht⟩ := cover i hi
    simpa only [P, actualJet, ht] using hrows ξ t
  have hzero := SquareDifferentialPolynomial.kernel_zero_from_polynomial_kernel
    alg h η hη hF z hz z_nonzero q P htri hconstant hid
  constructor
  · intro r
    obtain ⟨a, b, hab, hpair⟩ := pairIndex_upper_surjective (split.symm (Sum.inl r))
    simpa [q, hab, hpair] using hzero a b
  · intro s
    obtain ⟨a, b, hab, hpair⟩ := pairIndex_upper_surjective (split.symm (Sum.inr s))
    simpa [q, hab, hpair] using hzero a b

end ActualAlgorithm

end SquareDifferentialSixCoordinates
