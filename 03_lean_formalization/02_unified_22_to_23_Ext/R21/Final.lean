import R21.NConclusion

set_option autoImplicit false
open scoped BigOperators
universe u

theorem noExact21 (K : Type u) [Field K] :
    ¬ ∃ U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K,
      ∀ A B : Matrix (Fin 3) (Fin 3) K,
        B * A =
          ∑ i : Fin 21, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i := by
  rintro ⟨U, V, W, h⟩
  exact R21.Terminal.finish K U V W h

#print axioms noExact21
#check @noExact21
