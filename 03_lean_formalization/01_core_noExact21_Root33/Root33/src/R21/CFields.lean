import R21.CSlice
import MMRank.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option autoImplicit false
open Matrix Module
open scoped BigOperators
universe u v
namespace R21

variable {K : Type u} [Field K] {L : Type v} [Field L]
  {U V W : Terms K}

def extendTerms (f : K →+* L) (U : Terms K) : Terms L := fun i => (U i).map f

theorem Exact21.extend (h : Exact21 U V W) (f : K →+* L) :
    Exact21 (extendTerms f U) (extendTerms f V) (extendTerms f W) := by
  let a : MMRank.ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) (Fin 21) :=
    { U := U, V := V, W := W, exact_formula := h }
  exact (a.map f).exact_formula

theorem enlarge_space (n : ℕ) (hn : n ≤ 9) (E : Submodule K (Mat K)) (hd : finrank K E ≤ n) :
    ∃ F : Submodule K (Mat K), E ≤ F ∧ finrank K F = n := by
  suffices ∀ m, finrank K E + m = n → ∃ F : Submodule K (Mat K), E ≤ F ∧ finrank K F = n by
    exact this (n - finrank K E) (by omega)
  intro m
  clear hd
  induction m generalizing E with
  | zero => intro he; exact ⟨E,le_rfl,by simpa using he⟩
  | succ m ih =>
    intro he
    have ht : E ≠ ⊤ := by
      intro h
      rw [h,finrank_top,show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix]] at he
      omega
    have hex : ∃ x, x ∉ E := by
      by_contra! h
      exact ht (top_unique (fun x _ => h x))
    obtain ⟨x,hx⟩ := hex
    have hx0 : x ≠ 0 := by intro h; subst x; exact hx E.zero_mem
    let F := E ⊔ K ∙ x
    have hlt : E < F := lt_of_le_of_ne le_sup_left (by
      intro eq
      have incl : (K ∙ x) ≤ F := le_sup_right
      have hm : x ∈ F := incl (Submodule.mem_span_singleton_self x)
      exact hx (eq.symm ▸ hm))
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    have ha := Submodule.finrank_sup_add_finrank_inf_eq E (K ∙ x)
    rw [finrank_span_singleton hx0] at ha
    change finrank K F + _ = _ at ha
    obtain ⟨G,hg,dg⟩ := ih F (by omega)
    exact ⟨G,hlt.le.trans hg,dg⟩

theorem map_space_four (f : K →+* L) (E : Submodule K (Mat K)) (hd : finrank K E = 4) :
    ∃ F : Submodule L (Mat L), finrank L F = 4 ∧ ∀ X ∈ E, X.map f ∈ F := by
  let b := Module.finBasisOfFinrankEq K E hd
  let y : Fin 4 → Mat L := fun i => (b i).val.map f
  let S := Submodule.span L (Set.range y)
  have hs : finrank L S ≤ 4 := by
    have h := finrank_range_le_card (R := L) y
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨F,hF,h4⟩ := enlarge_space 4 (by decide) S hs
  refine ⟨F,h4,?_⟩
  intro X hx
  let z : E := ⟨X,hx⟩
  have he : X.map f = ∑ i, f (b.repr z i) • y i := by
    have hb : X = ∑ i, b.repr z i • (b i).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        (congrArg Subtype.val (b.sum_repr z)).symm
    rw [hb]
    ext r c
    simp [y,Matrix.sum_apply,Matrix.smul_apply,map_sum]
  rw [he]
  exact hF (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i)))

theorem CapFour.descend (f : K →+* L) (hc : CapFour (extendTerms f U)) : CapFour U := by
  intro E hd I hi
  obtain ⟨F,hf,hm⟩ := map_space_four f E hd
  exact hc F hf I (fun i h => hm _ (hi i h))

theorem Exact21.cap_from_closure (h : Exact21 U V W)
    (hc : ∀ A B C : Terms (AlgebraicClosure K), Exact21 A B C → CapFour A) : CapFour U := by
  let f := algebraMap K (AlgebraicClosure K)
  exact CapFour.descend f (hc _ _ _ (h.extend f))

end R21
