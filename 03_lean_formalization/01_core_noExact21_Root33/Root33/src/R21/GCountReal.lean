import R21.GAxisSpan2
import R21.GPureCount3
import R21.GMixedSizes3
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical BigOperators
namespace D4R21

theorem actual_axis_count {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hvn : ∀ i, alg.V i ≠ 0) (G : Set I) (h7 : G.ncard = 7)
    (x y r s u v f g : Fin 3 → K) (l : G → K)
    (hux : u ⬝ᵥ x = 1) (hvy : v ⬝ᵥ y = 1)
    (hrs : LinearIndependent K ![r,s])
    (hspan : alg.toCoefficients.supportedTests G = Submodule.span K {vecMulVec x r,vecMulVec y s})
    (hz : (∑ i : G, l i • alg.V i.val) = 0) :
    let a := fun i : G => alg.toCoefficients.gamma (vecMulVec x r) i.val
    let b := fun i : G => alg.toCoefficients.gamma (vecMulVec y s) i.val
    let P := {i | a i ≠ 0 ∧ b i = 0}
    let Q := {i | b i ≠ 0 ∧ a i = 0}
    let M := {i | a i ≠ 0 ∧ b i ≠ 0}
    (∀ i, a i ≠ 0 ∨ b i ≠ 0) →
    (∃ i, a i ≠ 0 ∧ b i ≠ 0) →
    (∀ i, b i • (u ᵥ* alg.U i.val) = l i • f) →
    (∀ i, a i • (v ᵥ* alg.U i.val) = l i • g) →
    (∀ i, l i ≠ 0 ↔ a i ≠ 0 ∧ b i ≠ 0) →
    (M.ncard = 3 ∧ P.ncard = 2 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 3 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3) := by
  intro a b P Q M hcov hm hp hq hs
  have hA : vecMulVec x r ∈ alg.toCoefficients.supportedTests G := by
    rw [hspan]; exact Submodule.subset_span (by simp)
  have hB : vecMulVec y s ∈ alg.toCoefficients.supportedTests G := by
    rw [hspan]; exact Submodule.subset_span (by simp)
  have hr : r ≠ 0 := hrs.ne_zero 0
  have ht : s ≠ 0 := hrs.ne_zero 1
  have hpure := axis_pure_card a b l (fun i => u ᵥ* alg.U i.val) f hp
    (axis_span alg G x u r hA hux hr)
  have hother := axis_pure_card b a l (fun i => v ᵥ* alg.U i.val) g hq
    (axis_span alg G y v s hB hvy ht)
  exact seven_mix_sizes (fun i : G => alg.V i.val) a b l
    (by rw [Set.fintypeCard_eq_ncard,h7]) (fun i => hvn i.val) hs hz hm hcov hpure hother

#print axioms actual_axis_count
end D4R21
