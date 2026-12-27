import R21.D0Square
set_option autoImplicit false
open Module MMRank
open scoped Classical
namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem total_square_of_sums (P Q X Y D R : Submodule K (J → K))
    (hp : P = D ⊔ X) (hq : Q = D ⊔ Y)
    (hm : ∀ x ∈ X, ∀ q ∈ Q, x*q ∈ R)
    (hn : ∀ y ∈ Y, ∀ p ∈ P, p*y ∈ R)
    (ht : R ⊔ P * Q = ⊤) : R ⊔ D * D = ⊤ := by
  apply top_unique
  rw [← ht]
  refine sup_le le_sup_left (Submodule.mul_le.mpr ?_)
  intro p hp' q hq'
  rw [hp] at hp'
  obtain ⟨d,hd,x,hx,rfl⟩ := Submodule.mem_sup.mp hp'
  rw [add_mul]
  refine Submodule.add_mem _ ?_ (Submodule.mem_sup_left (hm x hx q hq'))
  rw [hq] at hq'
  obtain ⟨c,hc,y,hy,rfl⟩ := Submodule.mem_sup.mp hq'
  rw [mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mul_mem_mul hd hc))
    (Submodule.mem_sup_left (hn y hy d ?_))
  rw [hp]
  exact Submodule.mem_sup_left hd

theorem rank_map_codim (P R : Submodule K (J → K)) (hle : P ≤ R)
    {T : Type*} [Fintype T] (D : (J → K) →ₗ[K] (T → K)) :
    finrank K (R.map D) + finrank K P ≤ finrank K R + finrank K (P.map D) := by
  have hdim (S : Submodule K (J → K)) := (D.domRestrict S).finrank_range_add_finrank_ker
  have hP := hdim P
  have hR := hdim R
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq P,Submodule.map_comap_subtype] at hP
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq R,Submodule.map_comap_subtype] at hR
  have h := Submodule.finrank_mono (show P ⊓ D.ker ≤ R ⊓ D.ker from inf_le_inf hle le_rfl)
  omega

#print axioms total_square_of_sums
#print axioms rank_map_codim
end Kernel21.D0
