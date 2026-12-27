import R21.WExterior
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η) {x : Col K}

theorem coeffs (a b c : K) (h : a • f.a + b • f.b + c • f.c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have he : ∑ j : Fin 3, (![a,b,c] : Fin 3 → K) j • ![f.a,f.b,f.c] j = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using h
  have hh := Fintype.linearIndependent_iff.mp f.abc _ he
  exact ⟨hh 0,hh 1,hh 2⟩

theorem slide (u v a b : K) (g : Col K)
    (h1 : u • f.a + v • f.b = a • g) (h2 : u • f.b + v • f.c = b • g) :
    u = 0 ∧ v = 0 := by
  have hh : (b*u) • f.a + (b*v-a*u) • f.b + (-(a*v)) • f.c = 0 := by
    rw [sub_smul,neg_smul,← smul_smul,← smul_smul,← smul_smul,← smul_smul]
    calc
      _ = b • (u • f.a + v • f.b) - a • (u • f.b + v • f.c) := by rw [smul_add,smul_add];abel
      _ = 0 := by rw [h1,h2,smul_smul,smul_smul,mul_comm,sub_self]
  obtain ⟨ha,hb,hc⟩ := f.coeffs _ _ _ hh
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · exact ⟨hu,hv⟩
    have hz := (mul_eq_zero.mp (neg_eq_zero.mp hc)).resolve_right hv
    have ht := (f.coeffs u v 0 (by rw [zero_smul,add_zero,h1,hz,zero_smul])).2.1
    exact ⟨hu,ht⟩
  · have h0 := (mul_eq_zero.mp ha).resolve_right hu
    exact (f.coeffs 0 u v (by rw [zero_smul,zero_add,h2,h0,zero_smul])).2

include f in
theorem no_unit [IsAlgClosed K] (hb : Bounds d) (hx : Common d η x) (hx0 : x ≠ 0)
    (hc : (G d η).ncard = 17) (j : Out d η) : ¬ IsUnit (d.U j.val) := by
  intro hu
  let g := x ᵥ* d.V j.val
  let y := x ᵥ* hu.unit.inv
  have he (T : Box K) (ht : T ∈ L d η) : ∃ a : K, g ᵥ* T = a • y := by
    obtain ⟨a,ha⟩ := out_scalar f.five hx hx0 hc j T ht
    have hh := congrArg (fun v => v ᵥ* hu.unit.inv) ha
    change (g ᵥ* T ᵥ* d.U j.val) ᵥ* hu.unit.inv = _ at hh
    rw [vecMul_vecMul,show d.U j.val * hu.unit.inv = 1 from hu.unit.val_inv,vecMul_one,smul_vecMul] at hh
    exact ⟨a,hh⟩
  have hz (z : f.R) : g ᵥ* f.front z = 0 ∧ g ᵥ* f.back z = 0 := by
    obtain ⟨a,ha⟩ := he _ (f.front_mem hb z)
    obtain ⟨b,hb'⟩ := he _ (f.back_mem hb z)
    simp only [front,back,LinearMap.coe_mk,AddHom.coe_mk,vecMul_add,vecMul_vecMulVec] at ha hb' ⊢
    obtain ⟨h1,h2⟩ := f.slide _ _ _ _ y ha hb'
    simp [h1,h2]
  obtain ⟨⟨z,w⟩,hw⟩ := (f.combine_bij hb).2 ⟨d.W j.val,out_mem j⟩
  have hm : f.front z + f.back w = d.W j.val := congrArg Subtype.val hw
  have hi : g ᵥ* d.W j.val ᵥ* d.U j.val = x := out_identity f.five hx hx0 hc j
  rw [← hm,vecMul_add,(hz z).1,(hz w).2,zero_add,zero_vecMul] at hi
  exact hx0 hi.symm

theorem still [IsAlgClosed K] (hb : Bounds d) : f.Stable := by
  by_contra hn
  obtain ⟨hc,x,hx,hh⟩ := f.motion hb hn
  let J := G d η
  have hupper (j : Fin 21) : (d.U j).rank ≤ if j ∈ J then 1 else 2 := by
    split
    · obtain ⟨r,ha⟩ := f.pureU j ‹_›
      rw [← ha]
      exact Matrix.rank_vecMulVec_le _ _
    · have hnu := f.no_unit hb hh hx hc (⟨j,‹_›⟩ : Out d η)
      have hr : (d.U j).rank ≠ Fintype.card (Fin 3) := fun he => hnu
        (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he))
      have hl := (d.U j).rank_le_card_height
      rw [Fintype.card_fin] at hr hl
      omega
  have ht : 27 ≤ ∑ j : Fin 21, if j ∈ J then 1 else 2 :=
    (show 27 ≤ ∑ j, (d.U j).rank from MMRank.actual_rank_sum_lower d).trans
      (Finset.sum_le_sum (fun j _ => hupper j))
  have hd := J.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hd
  change J.ncard = 17 at hc
  have hx' : (∑ j : Fin 21, if j ∈ J then 1 else 2) = J.ncard + 2 * Jᶜ.ncard := by
    have he (j : Fin 21) : (if j ∈ J then 1 else 2) = (if j ∈ J then 1 else 0) +
        (if j ∈ Jᶜ then 2 else 0) := by by_cases h : j ∈ J <;> simp [h]
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,
      Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one]
    rw [Set.ncard_eq_toFinset_card,Set.ncard_eq_toFinset_card,mul_comm 2]
    simp [J]
  omega
end Frame
end R21.W
