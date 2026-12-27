import R21.CClassification

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

abbrev Col (K : Type u) := Fin 3 → K
variable {K : Type u} [Field K] {T : Submodule K (Mat K)}
  {F G : Submodule K ((Fin 3 → K))}

def sends (B : Mat K) (F G : Submodule K ((Fin 3 → K))) : Prop :=
  ∀ x ∈ F, B *ᵥ x ∈ G

theorem sends_sub {A B : Mat K} (ha : sends (A+B) F G) (hb : sends A F G) :
    sends B F G := by
  intro x hx
  have hh := ha x hx
  rw [Matrix.add_mulVec] at hh
  simpa using G.sub_mem hh (hb x hx)

theorem sends_union (T : Submodule K (Mat K)) (F G H L : Submodule K ((Fin 3 → K)))
    (h : ∀ B ∈ T, sends B F G ∨ sends B H L) :
    (∀ B ∈ T, sends B F G) ∨ (∀ B ∈ T, sends B H L) := by
  by_cases hf : ∀ B ∈ T, sends B F G
  · exact Or.inl hf
  right
  push Not at hf
  obtain ⟨A,ha,hn⟩ := hf
  intro B hb
  by_contra hx
  rcases h (A+B) (T.add_mem ha hb) with he|he
  · rw [add_comm] at he
    exact hn (sends_sub he ((h B hb).resolve_right hx))
  · exact hx (sends_sub he ((h A ha).resolve_left hn))

theorem unit_injective (P : (Mat K)ˣ) : Function.Injective (P : Mat K).mulVecLin := by
  have he : Function.LeftInverse (fun y => (↑P⁻¹ : Mat K) *ᵥ y)
      (P : Mat K).mulVecLin := by
    intro y
    change (↑P⁻¹ : Mat K) *ᵥ ((P : Mat K) *ᵥ y) = y
    rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
  exact he.injective

theorem unit_nonzero (P : (Mat K)ˣ) (v : (Fin 3 → K)) (hv : v ≠ 0) :
    (P : Mat K) *ᵥ v ≠ 0 := by
  intro h
  exact hv (unit_injective P (by rw [map_zero]; exact h))

theorem trans_unit (P : (Mat K)ˣ) : IsUnit (P : Mat K)ᵀ := by
  refine ⟨⟨(P : Mat K)ᵀ,(↑P⁻¹ : Mat K)ᵀ,?_,?_⟩,rfl⟩
  · rw [← Matrix.transpose_mul,Units.inv_mul,Matrix.transpose_one]
  · rw [← Matrix.transpose_mul,Units.mul_inv,Matrix.transpose_one]

theorem read_of_image (hd : finrank K T = 4) (v : (Fin 3 → K))
    (P : Mat K) (hp : P ∈ T) (hn : P *ᵥ v ≠ 0) (hg : finrank K G = 1)
    (h : ∀ B ∈ T, B *ᵥ v ∈ G) : OneRead T := by
  let f := evalOn T v
  let S := f.ker.map T.subtype
  have hs : S ≤ T := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hz : ∀ A ∈ S, A *ᵥ v = 0 := by rintro _ ⟨x,hx,rfl⟩; exact hx
  have hr : f.range ≤ G := by rintro _ ⟨x,rfl⟩; exact h _ x.property
  have hm := Submodule.finrank_mono hr
  have hk := f.finrank_range_add_finrank_ker
  rw [← T.finrank_map_subtype_eq f.ker] at hk
  change finrank K f.range + finrank K S = finrank K T at hk
  exact ⟨S,v,P,hs,by omega,hz,hp,hn⟩

theorem sends_read (hd : finrank K T = 4) (P : (Mat K)ˣ) (hp : (P : Mat K) ∈ T)
    (hf : 1 ≤ finrank K F) (hg : finrank K F = finrank K G) (hu : finrank K F ≤ 2)
    (h : ∀ B ∈ T, sends B F G) : OneRead T ∨ OneRead (transposeSpace T) := by
  by_cases he : finrank K F = 1
  · have hn : F ≠ ⊥ := by intro hz; rw [hz,finrank_bot] at he; omega
    obtain ⟨v,hv,h0⟩ := F.ne_bot_iff.mp hn
    exact Or.inl (read_of_image hd v P hp (unit_nonzero P v h0) (he.symm.trans hg).symm
      (fun B hb => h B hb v hv))
  have hfo : finrank K (coordinateOrthogonal F) = 1 := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    omega
  have hgo : finrank K (coordinateOrthogonal G) = 1 := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    omega
  have hn : coordinateOrthogonal G ≠ ⊥ := by intro hz; rw [hz,finrank_bot] at hgo; omega
  obtain ⟨v,hv,h0⟩ := (coordinateOrthogonal G).ne_bot_iff.mp hn
  right
  have hp' : (P : Mat K)ᵀ ∈ transposeSpace T := by
    change ((P : Mat K)ᵀ)ᵀ ∈ T
    rwa [Matrix.transpose_transpose]
  apply read_of_image ((trans_dim T).trans hd) v (P : Mat K)ᵀ hp'
    (unit_nonzero (trans_unit P).unit v h0) hfo
  intro B hb x hx
  have hm := h Bᵀ hb x hx
  have hz : (Bᵀ *ᵥ x) ⬝ᵥ v = 0 := hv _ hm
  change x ⬝ᵥ (B *ᵥ v) = 0
  rwa [Matrix.mulVec_transpose, ← dotProduct_mulVec] at hz

end R21
