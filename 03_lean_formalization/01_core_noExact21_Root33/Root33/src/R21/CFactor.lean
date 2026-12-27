import R21.CFlat

set_option autoImplicit false
open Matrix Module Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

theorem SliceCover.replicated (h : SliceCover U V W D J) (X : Mat K) (hX : X ∈ D)
    (x : Three K) (a : Fin 3) (t : Fin 10) (d : Fin 3) :
    (X *ᵥ x a t) d = ∑ i ∈ J, V i d a * (trace (U i * X) * readCopy (W i) x t) := by
  let z : CopyIndex → K := fun j => x j.2 t j.1
  have hh := congrArg (fun M : Matrix CopyIndex CopyIndex K => (M *ᵥ z) (d,a)) (h.copies_eq X hX)
  change (copies X *ᵥ z) (d,a) = _ at hh
  have hl : (copies X *ᵥ z) (d,a) = (X *ᵥ x a t) d := by
    simp [copies, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, z]
  rw [← hl, hh]
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : CopyIndex, trace (U i * X) * (V i d a * copyRight (W i) j) * z j) =
    V i d a * (trace (U i * X) * ∑ j : CopyIndex, copyRight (W i) j * z j)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def weights (X : Fin 5 → Mat K) (A : Mat K) (k : Fin 5) : K := trace (A * X k)

def atom (X : Fin 5 → Mat K) (A B C : Mat K) : Three K →ₗ[K] Three K :=
  (writeCopy B).comp ((wedgeTwo (weights X A)).comp (readCopy C))

theorem SliceCover.flat_sum (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D) :
    triplicate (flat X) = ∑ i ∈ J, atom X (U i) (V i) (W i) := by
  apply LinearMap.ext
  intro x
  funext a t d
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  change (X (triples t).1 *ᵥ x a (faces t).1) d -
    (X (triples t).2.1 *ᵥ x a (faces t).2.1) d +
    (X (triples t).2.2 *ᵥ x a (faces t).2.2) d = _
  rw [h.replicated _ (hX _), h.replicated _ (hX _), h.replicated _ (hX _),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [atom, LinearMap.comp_apply, writeCopy, wedgeTwo, weights, LinearMap.coe_mk,
    AddHom.coe_mk, mul_add, mul_sub]

theorem SliceCover.flat_bound (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D) :
    finrank K (flat X).range ≤ 2 * J.card := by
  let H (i : J) := (wedgeTwo (weights X (U i))).range
  let a : Three K →ₗ[K] (∀ i : J, H i) :=
    LinearMap.pi (fun i => (wedgeTwo (weights X (U i))).rangeRestrict.comp (readCopy (W i)))
  let b : (∀ i : J, H i) →ₗ[K] Three K :=
    { toFun := fun y => ∑ i : J, writeCopy (V i) (y i).val
      map_add' := by intro y z; simp [Finset.sum_add_distrib]
      map_smul' := by intro c y; simp [Finset.smul_sum] }
  have hf : triplicate (flat X) = b.comp a := by
    rw [h.flat_sum X hX]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply, ← Finset.sum_attach]
    rfl
  have hb := b.finrank_range_le
  have hm : (triplicate (flat X)).range ≤ b.range := by
    rw [hf]
    exact LinearMap.range_comp_le_range _ _
  have hu := (Submodule.finrank_mono hm).trans hb
  rw [triplicate_rank, Module.finrank_pi_fintype] at hu
  have hi : (∑ i : J, finrank K (H i)) ≤ ∑ _i : J, 6 :=
    Finset.sum_le_sum fun i _ => wedgeTwo_bound (weights X (U i))
  have hcard : (∑ _i : J, (6 : ℕ)) = J.card * 6 := by simp
  omega

theorem Exact21.eight_flat_bound (h : Exact21 U V W)
    (E : Submodule K (Mat K)) (I : Finset (Fin 21)) (hc : I.card = 8)
    (hI : ∀ i ∈ I, U i ∈ E) (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ sliceSpace E) :
    finrank K (flat X).range ≤ 26 := by
  have hb := (h.cover_compl E I hI).flat_bound X hX
  simpa [Finset.card_compl, hc] using hb

end R21
