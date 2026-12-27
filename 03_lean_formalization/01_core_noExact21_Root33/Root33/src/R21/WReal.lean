import R21.WOneEnd
import R21.CSmall
import R21.PlaneLink

set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

theorem bounds (d : Full K) : Bounds d := by
  have h : Exact21 d.U d.V d.W := d.exact_formula
  have plane {U V W : Terms K} (h₀ : Exact21 U V W)
      (y : Col K) (hy : y ≠ 0) (T : Set (Fin 21))
      (ht : ∀ i ∈ T, (U i)ᵀ *ᵥ y = 0) : T.ncard ≤ 7 := by
    let R := Finset.univ.filter (fun i => y ᵥ* U i ≠ 0)
    have hm : 14 ≤ R.card := Outside.all_plane_seven U V W h₀ y hy
    have hh : T.toFinset ⊆ Rᶜ := by
      intro i hi
      have hz := ht i (Set.mem_toFinset.mp hi)
      simp [R,← Matrix.mulVec_transpose,hz]
    have hc := Finset.card_le_card hh
    rw [Set.toFinset_card,Set.fintypeCard_eq_ncard,Finset.card_compl,Fintype.card_fin] at hc
    omega
  have row {U V W : Terms K} (h₀ : Exact21 U V W) (s : Col K)
      (hs : s ≠ 0) (T : Set (Fin 21)) (ht : ∀ i ∈ T, ∃ y, vecMulVec y s = (U i)ᵀ) :
      T.ncard ≤ 4 := by
    apply h₀.lineFour s hs
    intro i hi
    obtain ⟨y,hy⟩ := ht i hi
    refine ⟨y,?_⟩
    have he := congrArg Matrix.transpose hy
    rw [Matrix.transpose_transpose] at he
    rw [← he]
    ext a b
    simp [vecMulVec_apply,mul_comm]
  refine ⟨?_,?_,?_,?_,h.lineFour,?_⟩
  · simpa only [Matrix.transpose_transpose] using plane h.reflect.cyclic
  · simpa only [Matrix.transpose_transpose] using plane h.reflect
  · simpa only [Matrix.transpose_transpose] using row h.reflect.cyclic
  · simpa only [Matrix.transpose_transpose] using row h.reflect
  · intro T ht
    have hh := h.cyclic.smallCapacity _ ht T.toFinset
      (fun i hi => vs_mem d (Set.mem_toFinset.mp hi))
    rwa [Set.toFinset_card,Set.fintypeCard_eq_ncard] at hh

theorem Frame.rank_two_only {d : Full K} {η : Col K} [IsAlgClosed K] (f : Frame d η) :
    finrank K f.K₁ = 2 := f.two (bounds d)

end R21.W
