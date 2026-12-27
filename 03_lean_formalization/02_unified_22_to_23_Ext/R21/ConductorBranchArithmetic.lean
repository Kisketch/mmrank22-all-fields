import Std
set_option autoImplicit false




namespace MMRank21Bridge

structure ConductorTriple where
  d : Nat
  e : Nat
  z : Nat
  deriving DecidableEq

def admissible (t : ConductorTriple) : Bool :=
  decide (3 ≤ t.d + t.z) &&
  decide (t.d ≤ t.e) &&
  decide (t.d ≠ 0 ∨ t.e = 0) &&
  decide (t.z < 3 ∨ t.e ≤ 1) &&
  decide (t.z ≠ 4 ∨ (t.d = 0 ∧ t.e = 0))

def conductorBranches : List ConductorTriple :=
  ((List.range 5).flatMap fun z =>
    (List.range 7).flatMap fun d =>
      (List.range 7).map fun e => ⟨d, e, z⟩).filter admissible

theorem conductor_branch_count : conductorBranches.length = 49 := by decide

theorem normalized_conductor_numbers_mem (d e z growth : Nat)
    (twoConductor : 33 ≤ d + z + 2 * (21 - 6))
    (sandwich : 9 + 2 * e ≤ 21)
    (order : d ≤ e)
    (zeroConductor : d = 0 → e = 0)
    (productGrowth : 0 < z → 3 + z ≤ growth + 1)
    (productDimension : growth ≤ 6)
    (highZ : 3 ≤ z → e ≤ 1)
    (pointWord : d = 1 → e = 1 → z ≤ 3) :
    ConductorTriple.mk d e z ∈ conductorBranches := by
  have hz : z < 5 := by
    by_cases h : 0 < z
    · have hb := productGrowth h
      omega
    · omega
  have he : e < 7 := by omega
  have hd : d < 7 := by omega
  have hs : 3 ≤ d + z := by omega
  have hd0 : d ≠ 0 ∨ e = 0 := by
    by_cases h : d = 0
    · exact Or.inr (zeroConductor h)
    · exact Or.inl h
  have he1 : z < 3 ∨ e ≤ 1 := by
    by_cases h : z < 3
    · exact Or.inl h
    · exact Or.inr (highZ (by omega))
  have hz4 : z ≠ 4 ∨ (d = 0 ∧ e = 0) := by
    by_cases h : z = 4
    · right
      have hb := highZ (by omega)
      have hdz : d = 0 := by
        by_cases hdn : d = 0
        · exact hdn
        · have hh := pointWord (by omega) (by omega)
          omega
      exact ⟨hdz, zeroConductor hdz⟩
    · exact Or.inl h
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_flatMap.mpr
    refine ⟨z, List.mem_range.mpr hz, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨d, List.mem_range.mpr hd, ?_⟩
    exact List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩
  · simp [admissible, hs, order, hd0, he1, hz4]

-- The actual product space has dimension zero when Z is zero.
example : ConductorTriple.mk 3 3 0 ∈ conductorBranches := by
  apply normalized_conductor_numbers_mem 3 3 0 0 <;> decide

theorem conductor_counts_by_z :
    (List.range 5).map
      (fun z => (conductorBranches.filter (fun t => t.z == z)).length) =
      [10, 15, 21, 2, 1] := by decide

end MMRank21Bridge
