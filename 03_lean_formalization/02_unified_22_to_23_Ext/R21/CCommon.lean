import R21.CPairCore

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {T : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def Preserved (T : Submodule K (Mat K)) (F : Submodule K (Fin 3 → K)) : Prop :=
  ∀ A ∈ T, sends A F F

theorem Preserved.dual {F : Submodule K (Fin 3 → K)} (h : Preserved T F) :
    Preserved (transposeSpace T) (coordinateOrthogonal F) := by
  intro A ha v hv x hx
  have hh : (Aᵀ *ᵥ x) ⬝ᵥ v = 0 := hv _ (h Aᵀ ha x hx)
  change x ⬝ᵥ (A *ᵥ v) = 0
  rwa [Matrix.mulVec_transpose,← dotProduct_mulVec] at hh

theorem Preserved.line {F : Submodule K (Fin 3 → K)} (h : Preserved T F)
    (hd : finrank K F = 1) (x : Fin 3 → K) (hx : x ∈ F) (hn : x ≠ 0) :
    ∀ A ∈ T, A *ᵥ x ∈ K ∙ x := by
  have he : (K ∙ x) = F := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) ((finrank_span_singleton hn).trans hd.symm)
  rw [he]
  exact fun A ha => h A ha _ hx

theorem Preserved.has_atom [IsAlgClosed K] {F : Submodule K (Fin 3 → K)}
    (h : Preserved T F) (hd : finrank K F = 1) (ht : finrank K T = 3) (hn : NoChain T) :
    ∃ A ∈ T, A ≠ 0 ∧ A.rank ≤ 1 := by
  have hne : F ≠ ⊥ := by intro he; rw [he,finrank_bot] at hd; omega
  obtain ⟨x,hx,h0⟩ := F.ne_bot_iff.mp hne
  obtain ⟨A,ha,hA,_,hr⟩ := rank_one_in_kernel ht hn _ h0 (h.line hd x hx h0)
  exact ⟨A,ha,hA,hr⟩

theorem SliceCover.preserves (h : SliceCover U V W T J) (hc : J.card ≤ 11)
    (hi : (1 : Mat K) ∈ T) (A : Mat K) (ha : A ∈ T) :
    Preserved T A.mulVecLin.ker ∨ Preserved T A.mulVecLin.range := by
  apply sends_union
  intro B hb
  have hh := h.commutator_bound 1 A B hi ha hb
  have he := cross_sends (K := K) 1 A B (by omega)
  have hm (F : Submodule K (Fin 3 → K)) : F.map (1 : Mat K).mulVecLin = F := by
    ext x
    simp
  simpa only [inv_one,Units.val_one,hm] using he

theorem SliceCover.has_atom [IsAlgClosed K] (h : SliceCover U V W T J) (hc : J.card ≤ 11)
    (hs : FullSides T) (ht : finrank K T = 3) (hi : (1 : Mat K) ∈ T) :
    ∃ A ∈ T, A ≠ 0 ∧ A.rank ≤ 1 := by
  obtain ⟨A,ha,h0,x,_,hx,he⟩ := zero_mod (T := T) ⊤ ⊥
    (by rw [finrank_top,Submodule.finrank_quotient,finrank_bot,Nat.sub_zero])
    (by rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; decide)
    (by omega)
  have hk : A.mulVecLin.ker ≠ ⊥ := A.mulVecLin.ker.ne_bot_iff.mpr ⟨x,he,hx⟩
  have hkp : 1 ≤ finrank K A.mulVecLin.ker := by
    have : finrank K A.mulVecLin.ker ≠ 0 := fun h => hk (Submodule.finrank_eq_zero.mp h)
    omega
  have hd := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  by_cases hr : A.rank ≤ 1
  · exact ⟨A,ha,h0,hr⟩
  rcases h.preserves hc hi A ha with hp | hp
  · exact hp.has_atom (by omega) ht (h.noChain hc hs hi)
  · have he' : finrank K (coordinateOrthogonal A.mulVecLin.range) = 1 := by
      rw [finrank_coordinateOrthogonal,Matrix.finrank_range_mulVecLin,Fintype.card_fin]
      omega
    have ht' := (trans_dim T).trans ht
    have hi' : (1 : Mat K) ∈ transposeSpace T := by
      change (1 : Mat K)ᵀ ∈ T
      rwa [Matrix.transpose_one]
    obtain ⟨B,hB,hne,hbr⟩ := hp.dual.has_atom he' ht' (h.dual.noChain hc hs.dual hi')
    exact ⟨Bᵀ,hB,by simpa using hne,by rwa [Matrix.rank_transpose]⟩

theorem dual_range (A : Mat K) :
    (Aᵀ).mulVecLin.range = coordinateOrthogonal A.mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨y,rfl⟩ x hx
    change x ⬝ᵥ (Aᵀ *ᵥ y) = 0
    rw [dotProduct_comm,Matrix.mulVec_transpose,← dotProduct_mulVec,
      show A *ᵥ x = 0 from hx,dotProduct_zero]
  · have hd := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,Matrix.finrank_range_mulVecLin,Matrix.rank_transpose]
    omega

end R21
