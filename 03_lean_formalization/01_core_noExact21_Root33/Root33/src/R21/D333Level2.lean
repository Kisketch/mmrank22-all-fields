import R21.D333Core

set_option autoImplicit false

open Module

namespace Kernel21.D0

/-- A sufficiently large space with the stated product constraint has a level
index, and each of its vectors is constant off that level. -/
theorem level_linear {K J : Type*} [Field K] [Fintype J]
    (f : J → K) (L : Submodule K (J → K)) (a : K)
    (hd : 4 ≤ finrank K L)
    (hh : ∀ w ∈ L, (f - a • (1 : J → K)) * w ∈
      Submodule.span K ({(1 : J → K), f} : Set (J → K))) :
    (∃ j, f j = a) ∧ ∀ w ∈ L, ∃ c : K, ∀ i, f i ≠ a → w i = c := by
  classical
  let S := Submodule.span K ({(1 : J → K), f} : Set (J → K))
  have hlevel : ∃ j, f j = a := by
    by_contra hno
    let multiply : L →ₗ[K] S :=
      { toFun := fun w => ⟨(f - a • (1 : J → K)) * (w : J → K), hh w w.property⟩
        map_add' := by
          intro u v
          apply Subtype.ext
          funext i
          change (f i - a * 1) * ((u : J → K) i + (v : J → K) i) =
            (f i - a * 1) * (u : J → K) i + (f i - a * 1) * (v : J → K) i
          exact mul_add _ _ _
        map_smul' := by
          intro c w
          apply Subtype.ext
          funext i
          change (f i - a * 1) * (c * (w : J → K) i) =
            c * ((f i - a * 1) * (w : J → K) i)
          ac_rfl }
    have hinj : Function.Injective multiply := by
      intro u v huv
      apply Subtype.ext
      funext i
      have hi := congrArg (fun z : S => (z : J → K) i) huv
      change (f i - a * 1) * (u : J → K) i =
        (f i - a * 1) * (v : J → K) i at hi
      have hn : f i - a * 1 ≠ 0 := by
        rw [mul_one]
        exact sub_ne_zero.mpr (fun he => hno ⟨i, he⟩)
      exact mul_left_cancel₀ hn hi
    have hdim : finrank K L ≤ finrank K S := by
      first
      | exact LinearMap.finrank_le_finrank_of_injective multiply hinj
      | exact LinearMap.finrank_le_finrank_of_injective hinj
      | rw [← (LinearEquiv.ofInjective multiply hinj).finrank_eq]
        exact Submodule.finrank_le _
    have hspan : finrank K S ≤ ({(1 : J → K), f} : Set (J → K)).ncard :=
      by simpa only [Set.toFinset_card, Set.fintypeCard_eq_ncard] using
           (finrank_span_le_card (R := K) ({(1 : J → K), f} : Set (J → K)))
    have hcard : ({(1 : J → K), f} : Set (J → K)).ncard ≤ 2 := by
      calc
        _ ≤ ({f} : Set (J → K)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    omega
  obtain ⟨j, hj⟩ := hlevel
  refine ⟨⟨j, hj⟩, ?_⟩
  intro w hw
  obtain ⟨b, c, hbc⟩ := Submodule.mem_span_pair.mp (hh w hw)
  have read (i : J) : b + c * f i = (f i - a) * w i := by
    have hi := congrArg (fun z : J → K => z i) hbc
    change b * 1 + c * f i = (f i - a * 1) * w i at hi
    simpa only [mul_one] using hi
  have hb : b = -(c * a) := by
    have hz : b + c * a = 0 := by simpa [hj] using read j
    calc
      b = (b + c * a) - c * a := by ring
      _ = -(c * a) := by rw [hz, zero_sub]
  refine ⟨c, ?_⟩
  intro i hi
  apply mul_left_cancel₀ (sub_ne_zero.mpr hi)
  calc
    (f i - a) * w i = b + c * f i := (read i).symm
    _ = (f i - a) * c := by rw [hb]; ring

#print axioms level_linear

end Kernel21.D0
