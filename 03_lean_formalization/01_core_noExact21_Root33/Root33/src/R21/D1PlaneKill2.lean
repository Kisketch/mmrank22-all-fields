import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I}

private theorem dot_plane_finrank (r : Vec K) (hr : r ≠ 0) :
    finrank K (dotProductBilin K K r).ker = 2 := by
  have hi : Function.Surjective (dotProductBilin K K r) := by
    obtain ⟨v, hv⟩ := exists_dotProduct_eq_one r hr
    intro c
    refine ⟨c • v, ?_⟩
    change r ⬝ᵥ (c • v) = c
    rw [dotProduct_smul, dotProduct_comm, hv, smul_eq_mul, mul_one]
  have h := (dotProductBilin K K r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hi, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at h
  omega

private theorem complement_cap_contra (p : Pair d) (len : Fintype.card I = 21)
    (s : Set p.J) (hs : s.ncard ≤ 7) (t : Set I) (ht : t.ncard ≤ 7)
    (hinc : Subtype.val '' sᶜ ⊆ t) : False := by
  classical
  have hc := (Set.ncard_le_ncard hinc (Set.toFinite _)).trans ht
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc
  have htotal := s.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at htotal
  omega

theorem left_plane_kill (p : Pair d) (len : Fintype.card I = 21)
    (cap : WPlanes d) (s : Set p.J) (hs : s.ncard ≤ 7) (r : Vec K) (hr : r ≠ 0)
    (U : Submodule K (Mat K)) (hsub : p.image sᶜ ≤ U) (hsmall : finrank K U ≤ 6)
    (h : ∀ v : Vec K, r ⬝ᵥ v = 0 → ∀ u : Vec K, vecMulVec v u ∈ U) : False := by
  classical
  let P := (dotProductBilin K K r).ker
  let T := (matricesInto (S := Fin 3) P).map
    (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hp : finrank K P = 2 := dot_plane_finrank r hr
  have hdim : finrank K T = 6 := by
    dsimp only [T]
    rw [LinearEquiv.finrank_map_eq, finrank_matricesInto, Fintype.card_fin, hp]
  have hle : T ≤ U := by
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    have he : (rowsInclusion (S := Fin 3) P b)ᵀ =
        ∑ i, vecMulVec (b i).val (Pi.single i 1) := by
      ext i j
      change (b j).val i = (∑ q, vecMulVec (b q).val (Pi.single q 1)) i j
      simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
    change (rowsInclusion (S := Fin 3) P b)ᵀ ∈ U
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => h (b i).val (b i).property _)
  have heq : T = U := Submodule.eq_of_le_of_finrank_eq hle
    (Nat.le_antisymm (Submodule.finrank_mono hle) (by rwa [hdim]))
  refine complement_cap_contra p len s hs _ (cap P hp).2 ?_
  rintro _ ⟨j, hj, rfl⟩
  have hw := hsub (p.memImage sᶜ j hj)
  rw [← heq] at hw
  obtain ⟨B, hB, hEq⟩ := hw
  change Bᵀ = d.W j.val at hEq
  change (d.W j.val)ᵀ ∈ matricesInto (S := Fin 3) P
  rwa [← hEq, transpose_transpose]

theorem right_plane_kill (p : Pair d) (len : Fintype.card I = 21)
    (cap : WPlanes d) (s : Set p.J) (hs : s.ncard ≤ 7) (r : Vec K) (hr : r ≠ 0)
    (U : Submodule K (Mat K)) (hsub : p.image sᶜ ≤ U) (hsmall : finrank K U ≤ 6)
    (h : ∀ u : Vec K, r ⬝ᵥ u = 0 → ∀ v : Vec K, vecMulVec v u ∈ U) : False := by
  classical
  let P := (dotProductBilin K K r).ker
  let T := matricesInto (S := Fin 3) P
  have hp : finrank K P = 2 := dot_plane_finrank r hr
  have hdim : finrank K T = 6 := by
    dsimp only [T]
    rw [finrank_matricesInto, Fintype.card_fin, hp]
  have hle : T ≤ U := by
    rintro _ ⟨b, rfl⟩
    have he : rowsInclusion (S := Fin 3) P b =
        ∑ i, vecMulVec (Pi.single i 1) (b i).val := by
      ext i j
      change (b i).val j = (∑ q, vecMulVec (Pi.single q 1) (b q).val) i j
      simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
    change rowsInclusion (S := Fin 3) P b ∈ U
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => h (b i).val (b i).property _)
  have heq : T = U := Submodule.eq_of_le_of_finrank_eq hle
    (Nat.le_antisymm (Submodule.finrank_mono hle) (by rwa [hdim]))
  refine complement_cap_contra p len s hs _ (cap P hp).1 ?_
  rintro _ ⟨j, hj, rfl⟩
  have hw := hsub (p.memImage sᶜ j hj)
  rw [← heq] at hw
  exact hw

#print axioms left_plane_kill
#print axioms right_plane_kill

end Kernel21.D0.Pair
