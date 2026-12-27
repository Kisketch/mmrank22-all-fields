import R21.OrdinaryStructure
set_option autoImplicit false
open Module Matrix R21.Split
open scoped Classical
namespace R21.Outside

theorem common_zero {K : Type*} [Field K] (p q : Vec K →ₗ[K] K) :
    ∃ y : Vec K, y ≠ 0 ∧ p y = 0 ∧ q y = 0 := by
  let f := p.prod q
  by_contra! hn
  have hi : Function.Injective f := by
    intro y z he
    by_contra hne
    have he' : f (y - z) = 0 := by rw [map_sub, he, sub_self]
    exact hn (y-z) (sub_ne_zero.mpr hne) (congrArg Prod.fst he') (congrArg Prod.snd he')
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  simp [Vec, finrank_prod] at hle

noncomputable def ordinarySet {K I : Type*} [Field K] [Fintype I]
    (a : I → Vec K →ₗ[K] K) (δ : Vec K →ₗ[K] K) (e : I) : Finset I :=
  Finset.univ.filter fun i => ¬ ∀ y ∈ δ.ker, a i y = a e y

theorem ordinary_lower {K I : Type*} [Field K] [Fintype I]
    (a : I → Vec K →ₗ[K] K) (B : (I → K) →ₗ[K] Mat K)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f)
    (δ : Vec K →ₗ[K] K) (e : I) :
    let S := supportedOn (K := K) (ordinarySet a δ e)
    3 ≤ finrank K (S.map B) ∧ 3 ≤ (ordinarySet a δ e).card ∧
    ∃ y : Vec K, y ≠ 0 ∧ δ y = 0 ∧ a e y = 0 ∧
      (injectRow y).range ≤ S.map B ∧
      ((ordinarySet a δ e).card ≤ 3 → S.map B = (injectRow y).range) := by
  intro S
  obtain ⟨y,hy,hδ,he⟩ := common_zero δ (a e)
  have hle : (injectRow y).range ≤ S.map B := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨k,hk⟩ := hread f
    refine ⟨Split.diag a y k,?_,hk y⟩
    intro j hj
    have hrow : ∀ t ∈ δ.ker, a j t = a e t := by
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    change a j y * k j = 0
    rw [hrow y hδ, he, zero_mul]
  have hinj : Function.Injective (injectRow y) := by
    have hex : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact hy (funext h)
    obtain ⟨i,hi⟩ := hex
    intro f g h
    funext j
    exact mul_left_cancel₀ hi (congrArg (fun M : Mat K => M i j) h)
  have hd : finrank K (injectRow y).range = 3 := by
    rw [LinearMap.finrank_range_of_inj hinj,finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hlow := Submodule.finrank_mono hle
  rw [hd] at hlow
  have hu := Submodule.finrank_map_le B S
  have heq : finrank K S = (ordinarySet a δ e).card := support_dim _
  refine ⟨hlow, by omega, y,hy,hδ,he,hle,fun h => ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

#print axioms ordinary_lower
end R21.Outside
