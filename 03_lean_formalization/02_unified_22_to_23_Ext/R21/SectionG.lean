import MMRank.CoordinateDecomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

open MMRank Module
open scoped Classical

namespace D4R21

variable {K I : Type*} [Field K] [Fintype I]

/-- If the evaluations on the supported section take two distinct values as
linear functionals on M, either evaluation class gives an E-stable projection. -/
theorem evaluationClass_projection_stable
    (M N E : Submodule K (I → K)) (G : Set I) (w : I → K)
    (hone : (1 : I → K) ∈ M) (hsupp : {i | w i ≠ 0} = G)
    (himage : M.map (LinearMap.mulRight K w) = coordinateSection K N G)
    (hsection : coordinateSection K E G = coordinateSection K N G)
    (hstable : ∀ v ∈ E, coordinateProjection K G v ∈ E)
    (i₀ j₀ : I)
    (hclasses : ∀ i ∈ G, (∀ m ∈ M, m i = m i₀) ∨ (∀ m ∈ M, m i = m j₀))
    (x : I → K) (hx : x ∈ M) (hsep : x i₀ ≠ x j₀) :
    ∀ v ∈ E, coordinateProjection K {i ∈ G | ∀ m ∈ M, m i = m i₀} v ∈ E := by
  classical
  let A : Set I := {i ∈ G | ∀ m ∈ M, m i = m i₀}
  change ∀ v ∈ E, coordinateProjection K A v ∈ E
  intro v hv
  have hvG : coordinateProjection K G v ∈ coordinateSection K E G := by
    exact mem_coordinateSection.mpr ⟨hstable v hv, fun i hi => by simp [hi]⟩
  rw [hsection, ← himage] at hvG
  obtain ⟨m, hm, heq⟩ := hvG
  let b := x j₀
  let c := m i₀ / (x i₀ - b)
  let y : I → K := c • (x - b • (1 : I → K))
  have hy : y ∈ M := M.smul_mem _ (M.sub_mem hx (M.smul_mem _ hone))
  have hyi (i : I) : y i = c * (x i - b) := by
    change c * (x i - b * 1) = _
    rw [mul_one]
  have hc : c * (x i₀ - b) = m i₀ :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hsep)
  have hproj : coordinateProjection K A v = LinearMap.mulRight K w y := by
    funext i
    have hei := congrFun heq i
    change m i * w i = coordinateProjection K G v i at hei
    change coordinateProjection K A v i = y i * w i
    rw [hyi]
    by_cases hi : i ∈ G
    · simp only [coordinateProjection_apply, Set.indicator_of_mem hi] at hei
      by_cases ha : i ∈ A
      · have heval : ∀ z ∈ M, z i = z i₀ := ha.2
        simp only [coordinateProjection_apply, Set.indicator_of_mem ha]
        rw [heval x hx, hc, ← heval m hm, hei]
      · have hother : x i = b :=
          ((hclasses i hi).resolve_left (fun heval => ha ⟨hi, heval⟩)) x hx
        simp [ha, hother]
    · have ha : i ∉ A := fun h => hi h.1
      have hw : w i = 0 := by
        by_contra hn
        exact hi (hsupp ▸ (show i ∈ {j | w j ≠ 0} from hn))
      simp [ha, hw]
  have hyG : LinearMap.mulRight K w y ∈ coordinateSection K E G := by
    rw [hsection, ← himage]
    exact ⟨y, hy, rfl⟩
  rw [hproj]
  exact (mem_coordinateSection.mp hyG).1

theorem three_classes_of_minimal_section
    (M N E : Submodule K (I → K)) (G : Set I) (w : I → K)
    (hone : (1 : I → K) ∈ M) (hsupp : {i | w i ≠ 0} = G)
    (himage : M.map (LinearMap.mulRight K w) = coordinateSection K N G)
    (hsection : coordinateSection K E G = coordinateSection K N G)
    (hstable : ∀ v ∈ E, coordinateProjection K G v ∈ E)
    (hmin : ∀ A : Set I, (∀ v ∈ E, coordinateProjection K A v ∈ E) →
       A ⊆ G → A.Nonempty → A = G)
    (hpos : G.Nonempty)
    (himage_dim : finrank K (M.map (LinearMap.mulRight K w)) = 2) :
    ∃ i ∈ G, ∃ j ∈ G, ∃ k ∈ G,
      (∃ x ∈ M, x i ≠ x j) ∧
      (∃ y ∈ M, y i ≠ y k) ∧
      (∃ z ∈ M, z j ≠ z k) := by
  classical
  obtain ⟨i,hi⟩ := hpos
  have hwne : w ≠ 0 := by
    intro h
    have hn : w i ≠ 0 := by simpa only [← hsupp, Set.mem_setOf_eq] using hi
    exact hn (congrFun h i)
  have hpair : ∃ j ∈ G, ∃ x ∈ M, x i ≠ x j := by
    by_contra hnone
    have hle : M.map (LinearMap.mulRight K w) ≤ Submodule.span K {w} := by
      rintro _ ⟨m, hm, rfl⟩
      have heq : LinearMap.mulRight K w m = m i • w := by
        funext l
        change m l * w l = m i * w l
        by_cases hl : l ∈ G
        · have hsame : m i = m l := by
            by_contra hne
            exact hnone ⟨l, hl, m, hm, hne⟩
          rw [hsame]
        · have hwzero : w l = 0 := by
            by_contra hne
            exact hl (hsupp ▸ (show l ∈ {a | w a ≠ 0} from hne))
          rw [hwzero, mul_zero, mul_zero]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
    have hbound := Submodule.finrank_mono hle
    rw [himage_dim, finrank_span_singleton hwne] at hbound
    omega
  obtain ⟨j, hj, x, hx, hsep⟩ := hpair
  refine ⟨i, hi, j, hj, ?_⟩
  by_contra hnone
  have hclasses : ∀ l ∈ G, (∀ m ∈ M, m l = m i) ∨ (∀ m ∈ M, m l = m j) := by
    intro l hl
    by_cases hli : ∃ y ∈ M, y i ≠ y l
    · right
      intro z hz
      by_contra hne
      exact hnone ⟨l, hl, show (∃ a ∈ M, a i ≠ a j) from ⟨x, hx, hsep⟩, hli, z, hz, Ne.symm hne⟩
    · left
      intro y hy
      by_contra hne
      exact hli ⟨y, hy, Ne.symm hne⟩
  let A : Set I := {l ∈ G | ∀ m ∈ M, m l = m i}
  have hA : A = G := hmin A
    (evaluationClass_projection_stable M N E G w hone hsupp himage hsection
      hstable i j hclasses x hx hsep)
    (fun _ hl => hl.1) ⟨i, hi, fun _ _ => rfl⟩
  have hjA : j ∈ A := hA.symm ▸ hj
  exact hsep (hjA.2 x hx).symm


#print axioms evaluationClass_projection_stable
#print axioms three_classes_of_minimal_section
end D4R21
