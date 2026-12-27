import R21.D333Core

set_option autoImplicit false
open Module

namespace Kernel21.D0

variable (K : Type*) [Field K] {J : Type*}

/-- Restrict a word to the coordinates in a set. -/
def restrictWord (s : Set J) : (J → K) →ₗ[K] (s → K) where
  toFun w i := w i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype J]

private theorem restrictWord_rank_nullity (s : Set J) (B : Submodule K (J → K)) :
    finrank K (B.map (restrictWord K s)) +
      finrank K (B ⊓ (restrictWord K s).ker : Submodule K (J → K)) =
        finrank K B := by
  classical
  let f := restrictWord K s
  have h := (f.domRestrict B).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← (Submodule.finrank_map_subtype_eq B (f.ker.comap B.subtype)),
    Submodule.map_comap_subtype] at h
  exact h

/-- A subspace of words constant on the selected coordinates costs at most one
dimension in the restriction image. -/
theorem restrictWord_finrank_add_le (s : Set J) {L B : Submodule K (J → K)}
    (hLB : L ≤ B) (hconstant : ∀ w ∈ L, ∃ c : K, ∀ i ∈ s, w i = c) :
    finrank K (B.map (restrictWord K s)) + finrank K L ≤ finrank K B + 1 := by
  classical
  letI : Fintype s := Fintype.ofFinite s
  let f := restrictWord K s
  let u : s → K := fun _ => 1
  have hspan : L.map f ≤ K ∙ u := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := hconstant w hw
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    funext i
    change c * 1 = w i
    simpa only [mul_one] using (hc i i.property).symm
  have himage : finrank K (L.map f) ≤ 1 := by
    have h := Submodule.finrank_mono hspan
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton, finrank_bot] at h
      omega
    · rw [finrank_span_singleton hu] at h
      exact h
  have hkernel := Submodule.finrank_mono (inf_le_inf_right f.ker hLB)
  have hL := restrictWord_rank_nullity K s L
  have hB := restrictWord_rank_nullity K s B
  change finrank K (L.map f) + finrank K (L ⊓ f.ker : Submodule K (J → K)) =
    finrank K L at hL
  change finrank K (B.map f) + finrank K (B ⊓ f.ker : Submodule K (J → K)) =
    finrank K B at hB
  change finrank K (B.map f) + finrank K L ≤ finrank K B + 1
  omega

theorem restrictWord_finrank_le_two (s : Set J) {L P : Submodule K (J → K)}
    (hLP : L ≤ P) (hL : 4 ≤ finrank K L) (hP : finrank K P = 5)
    (hconstant : ∀ w ∈ L, ∃ c : K, ∀ i ∈ s, w i = c) :
    finrank K (P.map (restrictWord K s)) ≤ 2 := by
  have h := restrictWord_finrank_add_le K s hLP hconstant
  omega

#print axioms restrictWord
#print axioms restrictWord_finrank_add_le
#print axioms restrictWord_finrank_le_two

end Kernel21.D0
