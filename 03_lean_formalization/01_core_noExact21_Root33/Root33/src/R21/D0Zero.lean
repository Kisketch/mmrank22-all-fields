import R21.D0ZeroRank

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem axis_output (s : Vec K) (axis : ∀ i ∈ p.ZY, e.τ ᵥ* d.V i ∈ K ∙ s) :
    (matricesInto (S := Fin 3) (dotProductBilin K K s).ker).map
      (transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap ≤ p.image p.activeY := by
  classical
  let P := (dotProductBilin K K s).ker
  have hone (v : P) (u : Vec K) : vecMulVec v.val u ∈ p.image p.activeY := by
    refine ⟨p.readU e.t u * p.readV e.τ v.val, mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩,
      (p.four e u v.val).2.2.2⟩
    intro i hi
    rw [Pi.mul_apply, p.on_axis e s axis v.val v.property i hi, mul_zero]
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have he : (rowsInclusion (S := Fin 3) P b)ᵀ =
      ∑ i, vecMulVec (b i).val (Pi.single i 1) := by
    ext i j
    change (b j).val i = (∑ q, vecMulVec (b q).val (Pi.single q 1)) i j
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
  change (rowsInclusion (S := Fin 3) P b)ᵀ ∈ _
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => hone (b i) _)

theorem zero_kill (e : p.Frame) (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 0) : False := by
  classical
  obtain ⟨s, hs, axis⟩ := p.zero_axis e len allY x y hx hy hd
  have hu := p.zero_rank e len allY x y hx hy hd
  let P := (dotProductBilin K K s).ker
  have hp : finrank K P = 2 := by
    have hi : Function.Surjective (dotProductBilin K K s) := by
      obtain ⟨v, hv⟩ := exists_dotProduct_eq_one s hs
      intro c
      refine ⟨c • v, ?_⟩
      change s ⬝ᵥ (c • v) = c
      rw [dotProduct_smul, dotProduct_comm, hv, smul_eq_mul, mul_one]
    have h := (dotProductBilin K K s).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hi, finrank_top, Module.finrank_self, Module.finrank_pi,
      Fintype.card_fin] at h
    unfold P
    omega
  have he := Submodule.eq_of_le_of_finrank_eq (p.axis_output e s axis)
    (Nat.le_antisymm (Submodule.finrank_mono (p.axis_output e s axis)) (by
      rw [LinearEquiv.finrank_map_eq, finrank_matricesInto, Fintype.card_fin, hp]
      exact hu))
  have hsub : Subtype.val '' p.activeY ⊆ {i | (d.W i)ᵀ ∈ matricesInto (S := Fin 3) P} := by
    rintro _ ⟨j, hj, rfl⟩
    have h := p.memImage p.activeY j hj
    rw [← he] at h
    obtain ⟨B, hB, hEq⟩ := h
    change Bᵀ = d.W j.val at hEq
    change (d.W j.val)ᵀ ∈ matricesInto P
    rwa [← hEq, transpose_transpose]
  have hh := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (cap P hp).2
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hh
  have h2 := p.holes_le_four allY
  have h3 := p.activeY.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, p.cardJ len] at h3
  omega

theorem zero_transfer (len : Fintype.card I = 21)
    (cap : ∀ g : Alg (RatFunc K) I, WPlanes g) (allY : EveryY (RatFunc K) I) :
    (p.ZX ∩ p.ZY).ncard ≠ 0 := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let r := p.extend (algebraMap K (RatFunc K))
  intro h
  obtain ⟨e'⟩ := r.frame_exists
  obtain ⟨x, hx⟩ := r.seesX_exists
  obtain ⟨y, hy⟩ := r.sees_exists
  apply r.zero_kill e' len allY (cap _) x y hx hy
  rw [← r.count_dark]
  unfold r
  rw [p.lift_X, p.lift_Y]
  exact h

end Kernel21.D0.Pair