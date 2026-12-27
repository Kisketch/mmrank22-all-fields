import R21.MixedCorrection
import R21.Rewrite
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem dual_pair {K : Type*} [Field K] (e : Fin 2 → Vec K)
    (he : LinearIndependent K e) : ∃ t : Fin 2 → Vec K, ∀ j k,
      e j ⬝ᵥ t k = if j = k then 1 else 0 := by
  let L := Fintype.linearCombination K e
  have hi : Function.Injective L := by
    intro a b hab
    apply sub_eq_zero.mp
    have hz : L (a - b) = 0 := by rw [map_sub,hab,sub_self]
    exact funext (Fintype.linearIndependent_iff.mp he (a-b)
      (by simpa only [L,Fintype.linearCombination_apply] using hz))
  obtain ⟨p,hp⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let t := fun j i => p (Pi.single i 1) j
  refine ⟨t,fun j k => ?_⟩
  have hl : L (Pi.single j 1) = e j := by
    simp [L,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have hj : p (e j) = Pi.single j 1 := by
    rw [← hl]; exact DFunLike.congr_fun hp (Pi.single j 1)
  have hdec : e j = ∑ i, e j i • (Pi.single i 1 : Vec K) := by
    ext; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  have ht : e j ⬝ᵥ t k = p (e j) k := by
    conv_rhs => rw [hdec,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]; rfl
  rw [ht,hj]
  simp [Pi.single_apply,eq_comm]

theorem span_two {K : Type*} [Field K] (e t : Fin 2 → Vec K)
    (he : LinearIndependent K e) (hd : ∀ j k, e j ⬝ᵥ t k = if j = k then 1 else 0)
    (x : Vec K) (hx : x ≠ 0) (hxe : ∀ j, x ⬝ᵥ e j = 0) (p : Vec K) (hp : x ⬝ᵥ p = 0) :
    p = (p ⬝ᵥ t 0) • e 0 + (p ⬝ᵥ t 1) • e 1 := by
  let L := evalRow x
  have hlt : L.ker < ⊤ := lt_top_iff_ne_top.mpr (fun hh =>
    evalRow_ne hx (LinearMap.ker_eq_top.mp hh))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hle : Submodule.span K (Set.range e) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hxe j
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (by rw [finrank_span_eq_card he,Fintype.card_fin];omega)
  have hpm : p ∈ Submodule.span K (Set.range e) := by rw [heq]; exact hp
  have hs : Set.range e = {e 0,e 1} := by
    ext y; constructor
    · rintro ⟨i,rfl⟩;fin_cases i <;> simp
    · intro h
      rcases Set.mem_insert_iff.mp h with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  rw [hs] at hpm
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hpm
  simp [add_dotProduct,smul_dotProduct,hd]

theorem make_chart {K : Type*} [Field K] (e s : Fin 2 → Vec K)
    (he : LinearIndependent K e) (hs : LinearIndependent K s)
    (x z : Vec K) (hx : x ≠ 0) (hz : z ≠ 0)
    (hxe : ∀ j, x ⬝ᵥ e j = 0) (hsz : ∀ j, s j ⬝ᵥ z = 0) :
    ∃ c : Chart K, c.e = e ∧ c.s = s ∧ c.x = x ∧ c.z = z := by
  obtain ⟨p,hp⟩ := dual_pair e he
  obtain ⟨t,ht⟩ := dual_pair s hs
  let coord := (evalZ (p 0)).prod (evalZ (p 1))
  have hpair (a b : Vec K) : ∃ A : Mat K, A *ᵥ e 0 = a ∧ A *ᵥ e 1 = b := by
    refine ⟨vecMulVec a (p 0) + vecMulVec b (p 1),?_,?_⟩ <;>
      simp [Matrix.add_mulVec,outer_at,dotProduct_comm (p 0),dotProduct_comm (p 1),hp]
  have hrow (C : Mat K) (hc : C *ᵥ z = 0) :
      C = vecMulVec (C *ᵥ t 0) (s 0) + vecMulVec (C *ᵥ t 1) (s 1) := by
    ext i j
    have hi := span_two s t hs ht z hz (fun l => (dotProduct_comm _ _).trans (hsz l))
      (C i) ((dotProduct_comm _ _).trans (congrFun hc i))
    exact congrFun hi j
  exact ⟨⟨e,s,t,z,x,coord,span_two e p he hp x hx hxe,hxe,ht,hsz,hpair,hrow⟩,rfl,rfl,rfl,rfl⟩

#print axioms make_chart
end R21.Outside
