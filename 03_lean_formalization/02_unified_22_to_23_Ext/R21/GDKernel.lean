import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import R21.GDPoly
set_option autoImplicit false
set_option maxHeartbeats 85000
open Matrix Module
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K]

abbrev Triple (X : Type*) := X × X × X

variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  {Y : Type*} [AddCommGroup Y] [Module K Y]

noncomputable def bottom (P : Triple X →ₗ[K] Y) : P.ker →ₗ[K] X where
  toFun v := v.val.1
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

noncomputable def projD (P : Triple X →ₗ[K] Y) : (bottom P).ker →ₗ[K] X where
  toFun v := v.val.val.2.1
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

noncomputable def projR (P : Triple X →ₗ[K] Y) : (bottom P).ker →ₗ[K] X where
  toFun v := v.val.val.2.2
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def Strict (P : Triple X →ₗ[K] Y) : Prop :=
  ∀ v : (bottom P).ker, v ≠ 0 → LinearIndependent K ![projD P v,projR P v]

private theorem domain_le_one [IsAlgClosed K] {U : Type*} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (D R : U →ₗ[K] X) (hd : finrank K X = 2)
    (hs : ∀ v : U, v ≠ 0 → LinearIndependent K ![D v,R v]) : finrank K U ≤ 1 := by
  have hi : Function.Injective (D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    exact (hs v hn).ne_zero (0 : Fin 2) hv
  have hp := LinearMap.finrank_le_finrank_of_injective hi
  by_contra! h
  have he : finrank K U = finrank K X := le_antisymm hp (by omega)
  let e := LinearEquiv.ofBijective (D)
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  let L := e.symm.toLinearMap.comp (R)
  letI : Nontrivial U := Module.nontrivial_of_finrank_pos
    (show 0 < finrank K U by omega)
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have hh := congrArg e hv.apply_eq_smul
  change e (e.symm (R v)) = e (a • v) at hh
  rw [LinearEquiv.apply_symm_apply,map_smul] at hh
  have hz : a • D v = R v := hh.symm
  exact (LinearIndependent.pair_iff' ((hs v hv.2).ne_zero 0)).mp (hs v hv.2) a hz

theorem bottom_small [IsAlgClosed K] (P : Triple X →ₗ[K] Y) (hd : finrank K X = 2)
    (hs : Strict P) : finrank K (bottom P).ker ≤ 1 := by
  exact domain_le_one (K := K) (U := ↥(bottom P).ker) (X := X) (projD P) (projR P) hd
    (fun v hv => hs v hv)

theorem rank_three [IsAlgClosed K] (P : Triple X →ₗ[K] Y) (hd : finrank K X = 2)
    (hs : Strict P) (hk : 3 ≤ finrank K P.ker) :
    finrank K P.ker = 3 ∧ (∃ D R : X, P (0,D,R) = 0 ∧ LinearIndependent K ![D,R]) ∧
      ∀ f : X, ∃ D R : X, P (f,D,R) = 0 := by
  have hu := Submodule.finrank_le (bottom P).range
  have hl := bottom_small P hd hs
  have hh := (bottom P).finrank_range_add_finrank_ker
  refine ⟨by omega,?_,?_⟩
  · have hn : (bottom P).ker ≠ ⊥ := by
      intro e
      rw [e,finrank_bot] at hh
      omega
    obtain ⟨v,hv,hv0⟩ := (bottom P).ker.ne_bot_iff.mp hn
    let w : (bottom P).ker := ⟨v,hv⟩
    have hz : v.val.1 = 0 := hv
    refine ⟨v.val.2.1,v.val.2.2,?_,hs w (fun e => hv0 (congrArg Subtype.val e))⟩
    rw [← hz]
    exact v.property
  · have he := Submodule.eq_of_le_of_finrank_eq (show (bottom P).range ≤ ⊤ from le_top)
      (by rw [finrank_top];omega)
    intro f
    obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp he f
    change v.val.1 = f at hv
    exact ⟨v.val.2.1,v.val.2.2,by rw [← hv];exact v.property⟩

theorem ker_cost (P : Triple X →ₗ[K] Y) (hd : finrank K X = 2) (hr : finrank K P.range ≤ 3) :
    3 ≤ finrank K P.ker := by
  have hh := P.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_prod,hd] at hh
  omega
end R21.GD
