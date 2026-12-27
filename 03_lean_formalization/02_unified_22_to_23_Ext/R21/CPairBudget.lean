import R21.CDeep

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {T : Submodule K (Mat K)}

def sliceFactors (U V : Terms K) (J : Finset (Fin 21)) (X : Mat K) : Mat K →ₗ[K] (J → K) :=
  LinearMap.pi fun i => trace (U i * X) • slicePair (V i)

theorem SliceCover.factor (h : SliceCover U V W T J) (X : Mat K) (hx : X ∈ T) (Y : Mat K) :
    synthesis W J (sliceFactors U V J X Y) = Y * X := by
  change (∑ i : J, (trace (U i * X) * trace (Y * V i)) • W i) = Y * X
  rw [h X hx Y,← Finset.sum_attach J]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_mul_comm Y]

noncomputable def zeroPart (U : Terms K) (J : Finset (Fin 21)) (X : Mat K) : (J → K) →ₗ[K] (J → K) := by
  classical
  exact {
    toFun := fun t i => if trace (U i * X) = 0 then t i else 0
    map_add' := by intro a b; funext i; by_cases h : trace (U i * X) = 0 <;> simp [h]
    map_smul' := by intro c x; funext i; by_cases h : trace (U i * X) = 0 <;> simp [h] }

theorem zeroPart_self (U V : Terms K) (J : Finset (Fin 21)) (X M : Mat K) :
    zeroPart U J X (sliceFactors U V J X M) = 0 := by
  classical
  funext i
  change (if trace (U i * X) = 0 then trace (U i * X) * trace (M * V i) else 0) = 0
  split <;> simp_all

theorem zeroPart_other (U V : Terms K) (J : Finset (Fin 21)) (X P M : Mat K)
    (h : sliceFactors U V J X M = 0) :
    zeroPart U J X (sliceFactors U V J P M) = sliceFactors U V J P M := by
  classical
  funext i
  have he := congrFun h i
  change trace (U i * X) * trace (M * V i) = 0 at he
  change (if trace (U i * X) = 0 then trace (U i * P) * trace (M * V i) else 0) =
    trace (U i * P) * trace (M * V i)
  split
  · rfl
  · rename_i hn
    rw [(mul_eq_zero.mp he).resolve_left hn,mul_zero]

theorem SliceCover.no_chain (h : SliceCover U V W T J) (hc : J.card ≤ 11)
    (hs : FullSides T) (P A : Mat K) (hp : P ∈ T) (ha : A ∈ T)
    (hunit : IsUnit P)
    (x y : Fin 3 → K) (hx : x ᵥ* A = 0) (hy : x ᵥ* P = y ᵥ* A) : x = 0 := by
  classical
  by_contra hn
  let S := synthesis W J
  let R := sliceFactors U V J A
  let L := sliceFactors U V J P
  let X : (Fin 3 → K) →ₗ[K] Mat K := (vecMulVecBilin K K).flip x
  let Y : (Fin 3 → K) →ₗ[K] Mat K := (vecMulVecBilin K K).flip y
  have hX (v : Fin 3 → K) : S (R (X v)) = 0 := by
    rw [show S (R (X v)) = _ from h.factor A ha (X v)]
    change vecMulVec v x * A = 0
    rw [vecMulVec_mul,hx,vecMulVec_zero]
  have hY (v : Fin 3 → K) : S (L (X v) - R (Y v)) = 0 := by
    rw [map_sub,show S (L (X v)) = _ from h.factor P hp (X v),
      show S (R (Y v)) = _ from h.factor A ha (Y v)]
    change vecMulVec v x * P - vecMulVec v y * A = 0
    rw [vecMulVec_mul,vecMulVec_mul,hy,sub_self]
  let f := R.comp X
  let g := ((L.comp X) - (R.comp Y)).domRestrict f.ker
  have hf : f.range ≤ S.ker := by rintro _ ⟨v,rfl⟩; exact hX v
  have hg : g.range ≤ S.ker := by rintro _ ⟨v,rfl⟩; exact hY v.val
  have hsep (v : f.ker) (hv : g v ∈ f.range) : v = 0 := by
    obtain ⟨w,hw⟩ := hv
    change R (X w) = L (X v.val) - R (Y v.val) at hw
    have he := congrArg (zeroPart U J A) hw
    change zeroPart U J A (sliceFactors U V J A (X w)) =
      zeroPart U J A (sliceFactors U V J P (X v.val) - sliceFactors U V J A (Y v.val)) at he
    rw [map_sub,zeroPart_self,zeroPart_self,sub_zero,zeroPart_other U V J A P _ v.property] at he
    have h0 := h.factor P hp (X v.val)
    rw [← he,map_zero] at h0
    have heq := congrArg (fun M : Mat K => M * (↑hunit.unit⁻¹ : Mat K)) h0.symm
    change X v.val * P * (↑hunit.unit⁻¹ : Mat K) = 0 * _ at heq
    rw [Matrix.mul_assoc,show P * (↑hunit.unit⁻¹ : Mat K) = 1 from hunit.unit.mul_inv,
      mul_one,zero_mul] at heq
    apply Subtype.ext
    by_contra hv'
    exact vecMulVec_ne_zero hv' hn heq
  have hinj : Function.Injective g := by
    intro v w he
    apply sub_eq_zero.mp
    apply hsep
    rw [map_sub,he,sub_self]
    exact Submodule.zero_mem _
  have hdis : Disjoint f.range g.range := by
    rw [Submodule.disjoint_def]
    rintro _ hx' ⟨v,rfl⟩
    rw [hsep v hx',map_zero]
  have hu := Submodule.finrank_mono (sup_le hf hg)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq f.range g.range
  rw [hdis.eq_bot,finrank_bot,add_zero,LinearMap.finrank_range_of_inj hinj] at hsup
  have hd := f.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have ht := S.finrank_range_add_finrank_ker
  rw [show S.range = ⊤ from h.synthesis_top hs,finrank_top,
    show finrank K (Mat K) = 9 by simp [Mat,Module.finrank_matrix],
    Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at ht
  omega

end R21
