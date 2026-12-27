import R21.D0Planes

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K I : Type*} [Field K] [Fintype I]

theorem shear_exists (d : Alg K I) (i j : I) (hij : i ≠ j) (c t : K)
    (hw : d.W i = c • d.W j) :
    ∃ d' : Alg K I, d'.V i = d.V i - t • d.V j ∧
      (∀ k, k ≠ i → d'.V k = d.V k) ∧ d'.W = d.W := by
  classical
  let U := Function.update d.U j ((d.U j) + (c * t) • d.U i)
  let V := Function.update d.V i ((d.V i) - t • d.V j)
  let a : Coefficients K (Fin 3) (Fin 3) (Fin 3) I := ⟨U, V, d.W⟩
  have he : a.IsExact := by
    intro A B
    let g := fun k => (trace (d.U k * A) * trace (d.V k * B)) • d.W k
    let Z := (trace (d.U i * A) * (t * trace (d.V j * B))) • d.W i
    have hs (k : I) :
        (trace (U k * A) * trace (V k * B)) • d.W k =
          (g k + (if k = j then Z else 0)) - (if k = i then Z else 0) := by
      by_cases hi : k = i
      · subst k
        simp [g, U, V, Z, hij, Matrix.sub_mul, Matrix.smul_mul, mul_sub, sub_smul]
      by_cases hj : k = j
      · subst k
        simp only [g, U, V, Z, Function.update_self, Function.update_of_ne hi, if_pos rfl,
          if_neg hi, sub_zero, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul, add_mul, add_smul, hw, smul_smul]
        simp [mul_assoc, mul_left_comm, mul_comm]
      · simp [U, V, g, hi, hj]
    rw [d.exact_formula]
    change (∑ k, g k) = ∑ k, (trace (U k * A) * trace (V k * B)) • d.W k
    simp_rw [hs]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  refine ⟨⟨a, he⟩, ?_, ?_, rfl⟩
  · exact Function.update_self i _ _
  · intro k hk
    exact Function.update_of_ne hk _ _

namespace Pair
variable {d : Alg K I} (p : Pair d)

theorem Yslots (cap : EveryY K I) (d' : Alg K I)
    (s : Set p.J) (hs : ∀ i ∈ s, ∀ v, trace (d'.V i.val * vecMulVec v p.r) = 0)
    (hf : ∀ i ∈ p.F, d'.V i = d.V i) : s.ncard ≤ 4 := by
  classical
  have hsub : Subtype.val '' s ∪ p.F ⊆ {i | ∀ v, trace (d'.V i * vecMulVec v p.r) = 0} := by
    rintro i (⟨j, hj, rfl⟩ | hi) v
    · exact hs j hj v
    · rw [hf i hi]
      exact p.vanishF hi v p.r p.orth
  have hm := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (cap d' p.r p.hr)
  have hd : Disjoint (Subtype.val '' s) p.F := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ hi
    exact i.property (Or.inl hi)
  rw [Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective, show p.F.ncard = 3 from p.left] at hm
  omega

theorem holes_le_four (cap : EveryY K I) : p.activeYᶜ.ncard ≤ 4 := by
  apply p.Yslots cap d _ _ (fun _ _ => rfl)
  intro i hi v
  exact Classical.byContradiction (fun hn => hi ⟨v, hn⟩)

theorem no_proportional (cap : EveryY K I) (holes : p.activeYᶜ.ncard = 4)
    (i j : p.J) (hi : i ∈ p.activeY) (hij : i ≠ j) (c t : K)
    (hw : d.W i.val = c • d.W j.val)
    (hy : ∀ v, p.readV p.r v i = t * p.readV p.r v j) : False := by
  classical
  obtain ⟨d', h1, h2, _⟩ := shear_exists d i.val j.val
    (fun h => hij (Subtype.ext h)) c t hw
  have hh : (insert i p.activeYᶜ).ncard ≤ 4 := by
    apply p.Yslots cap d'
    · intro k hk v
      rcases Set.mem_insert_iff.mp hk with rfl | hn
      · rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        exact sub_eq_zero.mpr (hy v)
      · have hki : k.val ≠ i.val := fun h => hn ((Subtype.ext h : k = i).symm ▸ hi)
        rw [h2 _ hki]
        exact Classical.byContradiction (fun h => hn ⟨v, h⟩)
    · intro k hk
      exact h2 k (fun he => i.property (Or.inl (he ▸ hk)))
  rw [Set.ncard_insert_of_notMem (by simpa using hi) (Set.toFinite _), holes] at hh
  omega

end Pair
end Kernel21.D0