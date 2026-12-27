import R21.GReadRank
import R21.GSeparation
import R21.GNoLine2
import R21.GDual
import R21.GThreeRank2
set_option autoImplicit false
open MMRank Matrix Module
namespace D4R21

/-- Seven visible labels supporting a minimal two-dimensional product section
give a genuine linear dependence among the original second coefficients. -/
theorem seven_product_forces_dependence {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21) (G : Set I) (h7 : G.ncard = 7)
    (hu : ∀ i ∈ G, alg.U i ≠ 0)
    (hv : ∀ i ∈ G, ∃ C ∈ alg.toCoefficients.supportedTests G,
      alg.toCoefficients.gamma C i ≠ 0)
    (M E : Submodule K (I → K)) (w : I → K)
    (hone : (1 : I → K) ∈ M) (hsupp : {i | w i ≠ 0} = G)
    (himage : M.map (LinearMap.mulRight K w) =
      coordinateSection K alg.toCoefficients.gamma.range G)
    (hsection : coordinateSection K E G = coordinateSection K alg.toCoefficients.gamma.range G)
    (hstable : ∀ v ∈ E, coordinateProjection K G v ∈ E)
    (hmin : ∀ A : Set I, (∀ v ∈ E, coordinateProjection K A v ∈ E) →
       A ⊆ G → A.Nonempty → A = G)
    (hdim : finrank K (alg.toCoefficients.supportedTests G) = 2) :
    ∃ i ∈ G, alg.V i ∈ Submodule.span K (alg.V '' (G \ {i})) := by
  classical
  by_contra hn
  have hV : ∀ i ∈ G, alg.V i ∉ Submodule.span K (alg.V '' (G \ {i})) :=
    fun i hi h => hn ⟨i,hi,h⟩
  have hpos : G.Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh, Set.ncard_empty] at h7
    omega
  have hdim' : finrank K (M.map (LinearMap.mulRight K w)) = 2 := by
    rw [himage, ← (alg.supportedTestsEquiv G).finrank_eq,hdim]
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ :=
    three_classes_of_minimal_section M alg.toCoefficients.gamma.range E G w hone
      hsupp himage hsection hstable hmin hpos hdim'
  let T := alg.toCoefficients.supportedTests G
  let D := (testRead alg G).range
  let f : I → ↥T → K := fun l x => alg.toCoefficients.gamma x.val l
  have pure (l : I) (hlG : l ∈ G) :
      ∃ p : Fin 3 → K, p ≠ 0 ∧ (fun x : ↥T => f l x • p) ∈ D := by
    obtain ⟨v,p,hp,h⟩ := exists_supportedTest_mulVec_eq_gamma_smul alg G l hlG
      (hV l hlG) (hu l hlG)
    exact ⟨p,hp,v,funext fun C => h C.val C.property⟩
  obtain ⟨p,hp,ha⟩ := pure i hi
  obtain ⟨q,hq,hb⟩ := pure j hj
  obtain ⟨r,hr,hc⟩ := pure k hk
  have sep (l m : I) (hm : m ∈ G) (hs : ∃ x ∈ M, x l ≠ x m) :
      ∃ x : ↥T, f l x = 0 ∧ f m x ≠ 0 := by
    obtain ⟨C,hC,h1,h2⟩ := supportedTest_of_separating_word alg M G w hone hsupp himage l m hm hs
    exact ⟨⟨C,hC⟩,h1,h2⟩
  obtain ⟨C0,h0,h0'⟩ := hv i hi
  have hall := three_pure_reads_common_image D (testRead_rank alg G h7)
    (f i) (f j) (f k) p q r hp hq hr ha hb hc (sep i j hj hij) (sep i k hk hik)
    (sep j k hk hjk) ⟨⟨C0,h0⟩,h0'⟩
  apply not_common_column_of_duals alg hl G h7 hv
    (fun l hlG => exists_supportedTest_mul_eq_gamma_smul alg G l hlG (hV l hlG)) r hr
  intro C hC v
  exact hall (testRead alg G v) ⟨v,rfl⟩ ⟨C,hC⟩

#print axioms exists_supportedTest_mul_eq_gamma_smul
#print axioms exists_supportedTest_mulVec_eq_gamma_smul
#print axioms seven_product_forces_dependence
end D4R21