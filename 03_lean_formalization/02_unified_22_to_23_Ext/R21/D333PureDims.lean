import R21.D333Support
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem preserve_normalized_rank (b : p.J → K)
    (A : Submodule K (p.J → K)) (hs : ∀ w ∈ A, ∀ j, w j ≠ 0 → j ∉ p.dark ∧ b j ≠ 0) :
    finrank K (A.map (p.normalizeWord b)) = finrank K A := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro u v h
  have hu := hs _ (A.sub_mem u.property v.property)
  apply Subtype.ext
  funext j
  by_contra hn
  have hh : (u.val-v.val) j ≠ 0 := sub_ne_zero.mpr hn
  obtain ⟨ha,hb⟩ := hu j hh
  have he : u.val j / b j = v.val j / b j := congrFun h ⟨j,ha⟩
  exact hn ((div_left_inj' hb).mp he)

theorem active_pure_dims (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K ((p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))) = 2 ∧
    finrank K ((p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))) = 2 := by
  constructor
  · refine Eq.trans (p.preserve_normalized_rank _ _ ?_) (p.rankX len)
    rintro _ ⟨u,rfl⟩ i hi
    exact ⟨fun h => hi (h.1 u),hx i ⟨u,hi⟩⟩
  · refine Eq.trans (p.preserve_normalized_rank _ _ ?_) (p.rankY len)
    rintro _ ⟨v,rfl⟩ i hi
    exact ⟨fun h => h.2 ⟨v,hi⟩,hy i ⟨v,hi⟩⟩

#print axioms active_pure_dims
end Kernel21.D0.Pair
