import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false
open Module
namespace D4R21

private theorem collinear_of_scale {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (p r : V) (a b : K) (hr : r ≠ 0) (hb : b ≠ 0)
    (h : a • p = b • r) : p ∈ Submodule.span K {r} := by
  have hn : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at h
    exact (smul_ne_zero hb hr) h.symm
  apply (Submodule.smul_mem_iff _ hn).mp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem three_pure_reads_common_image {K X V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (D : Submodule K (X → V)) [FiniteDimensional K D]
    (hd : finrank K D ≤ 2)
    (a b c : X → K) (p q r : V)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ha : (fun x => a x • p) ∈ D)
    (hb : (fun x => b x • q) ∈ D)
    (hc : (fun x => c x • r) ∈ D)
    (hab : ∃ x, a x = 0 ∧ b x ≠ 0)
    (hac : ∃ x, a x = 0 ∧ c x ≠ 0)
    (hbc : ∃ x, b x = 0 ∧ c x ≠ 0)
    (ha0 : ∃ x, a x ≠ 0) :
    ∀ f ∈ D, ∀ x, f x ∈ Submodule.span K {r} := by
  classical
  let u : X → V := fun x => a x • p
  let v : X → V := fun x => b x • q
  have hli : LinearIndependent K ![u,v] := by
    rw [linearIndependent_fin2]
    obtain ⟨x, hax, hbx⟩ := hab
    constructor
    · intro hh
      exact (smul_ne_zero hbx hq) (congrFun hh x)
    · intro d heq
      change d • v = u at heq
      have hvx : v x ≠ 0 := smul_ne_zero hbx hq
      have hdx : d • v x = 0 := by
        change (d • v) x = 0
        rw [heq]
        simp [u, hax]
      have hzero := (smul_eq_zero.mp hdx).resolve_right hvx
      obtain ⟨y,hay⟩ := ha0
      subst d
      rw [zero_smul] at heq
      exact (smul_ne_zero hay hp) (congrFun heq.symm y)
  have hset : Set.range (![u,v] : Fin 2 → (X → V)) = {u,v} := by
    ext x
    simp [eq_comm, or_comm]
  have hle : Submodule.span K {u,v} ≤ D := by
    rw [Submodule.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact ha
    · exact hb
  have heq : Submodule.span K {u,v} = D := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hh := Submodule.finrank_mono hle
    rw [← hset, finrank_span_eq_card hli, Fintype.card_fin] at hh ⊢
    omega
  rw [← heq] at hc
  obtain ⟨d,e,hde⟩ := Submodule.mem_span_pair.mp hc
  have heval (x : X) : d • (a x • p) + e • (b x • q) = c x • r := congrFun hde x
  have hp' : p ∈ Submodule.span K {r} := by
    obtain ⟨x,hbx,hcx⟩ := hbc
    have hx := heval x
    rw [hbx, zero_smul, smul_zero, add_zero, smul_smul] at hx
    exact collinear_of_scale p r _ _ hr hcx hx
  have hq' : q ∈ Submodule.span K {r} := by
    obtain ⟨x,hax,hcx⟩ := hac
    have hx := heval x
    rw [hax, zero_smul, smul_zero, zero_add, smul_smul] at hx
    exact collinear_of_scale q r _ _ hr hcx hx
  intro f hf x
  rw [← heq] at hf
  obtain ⟨l,m,rfl⟩ := Submodule.mem_span_pair.mp hf
  change l • (a x • p) + m • (b x • q) ∈ Submodule.span K {r}
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hp'))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hq'))

#print axioms three_pure_reads_common_image
end D4R21