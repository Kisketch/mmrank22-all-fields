import R21.SpanRewrite
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem triangular_shape {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (e s : Fin 2 → Vec K)
    (u v : Fin 2 → Fin 3 → Vec K) (b : Fin 3 → K) (f : Vec K)
    (hall : ∀ i ∉ J,
      (∃ k, U i = vecMulVec (e 0) (u 0 k) ∧
        V i = vecMulVec (v 0 k) (s 0) + b k • vecMulVec (v 1 2) (s 1)) ∨
      (∃ k, U i = vecMulVec (e 1) (u 1 k) ∧ V i = vecMulVec (v 1 k) (s 1)) ∨
      (∃ a c d : K, U i = a • vecMulVec (e 0) f + c • vecMulVec (e 1) (u 1 2) ∧
        V i = d • vecMulVec (v 1 2) (s 1))) :
    Shape U V W J e s := by
  let P := paired e u (vecMulVec (e 0) f)
  let Q := Stage.rightTri s v (v 1 2) b
  let S := Submodule.span K (Set.range fun j => atom (P j) (Q j))
  have hgen (j : SevenIndex) : atom (P j) (Q j) ∈ S :=
    Submodule.subset_span (Set.mem_range_self j)
  have h1 (k : Fin 3) : atom (vecMulVec (e 1) (u 1 k)) (vecMulVec (v 1 k) (s 1)) ∈ S := by
    have he : Q (.inl (1,k)) = vecMulVec (v 1 k) (s 1) := by simp [Q,Stage.rightTri]
    have hm := hgen (.inl (1,k))
    rw [he] at hm
    exact hm
  have hinside (i : Fin 21) (hi : i ∉ J) : atom (U i) (V i) ∈ S := by
    rcases hall i hi with ⟨k,hp,hq⟩|⟨k,hp,hq⟩|⟨a,c,d,hp,hq⟩
    · rw [hp,hq]
      have he : Q (.inl (0,k)) =
          vecMulVec (v 0 k) (s 0) + b k • vecMulVec (v 1 2) (s 1) := by simp [Q,Stage.rightTri]
      rw [← he]
      exact hgen (.inl (0,k))
    · rw [hp,hq]
      exact h1 k
    · rw [hp,hq,(atom_scalar _ _ d).2,atom_left]
      exact S.smul_mem _ (S.add_mem (S.smul_mem _ (hgen (.inr ()))) (S.smul_mem _ (h1 2)))
  obtain ⟨R,T,hr⟩ := span_rewrite U V W J P Q hinside
  exact ⟨u,v,R,T,Or.inr ⟨f,v 1 2,b,hr⟩⟩

#print axioms triangular_shape
end R21.Outside
