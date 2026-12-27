import R21.CRays

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {R : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def rays (A : Mat K) : Option (Fin 3) → Mat K
  | none => A
  | some j => axisUnit K j

theorem all_rays (hd : finrank K R = 4) (hg : diagSpace K ≤ R) (h : AllReads R)
    (A : Mat K) (ha : A ∈ R) (hn : A ∉ diagSpace K) (hr : A.rank ≤ 1)
    (B : Mat K) (hb : B ∈ R) (hbr : B.rank ≤ 1) :
    ∃ j, ∃ a : K, B = a • rays A j := by
  by_cases hx : B ∈ diagSpace K
  · by_cases hz : ∃ i, B i i ≠ 0
    · obtain ⟨i,hi⟩ := hz
      exact ⟨some i,_,diag_ray B hx hbr i hi⟩
    push Not at hz
    refine ⟨none,0,?_⟩
    rw [zero_smul]
    ext i j
    by_cases hi : i = j
    · subst j;exact hz i
    · exact (diag_mem B).mp hx i j hi
  obtain ⟨a,he⟩ := ray_unique hd hg h A ha hn hr B hb hx hbr
  exact ⟨none,a,he.symm⟩

theorem simple_axis (i : Fin 3) : (axisUnit K i).rank ≤ 1 := by
  unfold axisUnit
  rw [Matrix.single_eq_single_vecMulVec_single]
  exact Matrix.rank_vecMulVec_le _ _

theorem change_rank (P Q : (Mat K)ˣ) (M : Mat K) :
    (changeCoeff Q P M).rank ≤ M.rank := by
  change ((P : Mat K) * M * (Q : Mat K)).rank ≤ M.rank
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem diagonal_three (T : Submodule K (Mat K)) (ht : finrank K T = 3)
    (hs : SimpleTriple T) :
    ∃ Y : Fin 3 → Mat K, (∀ i, Y i ∈ T) ∧ (∀ i, (Y i).rank ≤ 1) ∧ LinearIndependent K Y := by
  obtain ⟨P,Q,hp⟩ := hs.axes
  let f := changeCoeff Q P
  have hi : Function.Injective f := by
    have hh : Function.LeftInverse (changeCoeff Q⁻¹ P⁻¹) f := by
      intro A
      change (↑P⁻¹ : Mat K) * ((P : Mat K) * A * (Q : Mat K)) * (↑Q⁻¹ : Mat K) = _
      rw [← Matrix.mul_assoc (↑P⁻¹ : Mat K), ← Matrix.mul_assoc (↑P⁻¹ : Mat K),
        Units.inv_mul,one_mul,Matrix.mul_assoc,Units.mul_inv,mul_one]
    exact hh.injective
  have hm (i) : (f ∘ axisUnit K) i ∈ T := by
    change (P : Mat K) * axisUnit K i * (Q : Mat K) ∈ T
    exact hp i
  refine ⟨f ∘ axisUnit K,hm,?_,axis_independent.map' f (LinearMap.ker_eq_bot.mpr hi)⟩
  intro i
  exact (change_rank P Q (axisUnit K i)).trans (simple_axis i)

theorem SliceCover.sparse [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) (hg : diagSpace K ≤ R)
    (A : Mat K) (ha : A ∈ R) (hn : A ∉ diagSpace K) (hR : A.rank ≤ 1)
    (i : Fin 21) (hi : i ∈ J) (j k : Option (Fin 3))
    (hj : trace (U i * rays A j) ≠ 0) (hk : trace (U i * rays A k) ≠ 0) : j = k := by
  classical
  obtain ⟨T,ht,ht3,hz,_,hs⟩ := h.section hc hd hr i hi
  obtain ⟨Y,hy,hy1,hli⟩ := diagonal_three T ht3 hs
  choose g c e using fun t => all_rays hd hg hr A ha hn hR (Y t) (ht (hy t)) (hy1 t)
  let G := Finset.univ.image g
  have hh : Submodule.span K (Set.range Y) ≤
      Submodule.span K (Set.range fun t : G => rays A t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g t,Finset.mem_image_of_mem g
      (Finset.mem_univ t)⟩,rfl⟩)
  have hlo := (Submodule.finrank_mono hh).trans (finrank_range_le_card (R := K) (fun t : G => rays A t))
  rw [finrank_span_eq_card hli,Fintype.card_fin,Fintype.card_coe] at hlo
  have hdis (r) (h0 : trace (U i * rays A r) ≠ 0) : r ∈ Gᶜ := by
    apply Finset.mem_compl.mpr
    intro hm
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hm
    have he := hz _ (hy t)
    rw [e,Matrix.mul_smul,trace_smul,smul_eq_mul] at he
    have hc0 := (mul_eq_zero.mp he).resolve_right h0
    exact hli.ne_zero t (by rw [e,hc0,zero_smul])
  have hb : Gᶜ.card ≤ 1 := by
    rw [Finset.card_compl,show Fintype.card (Option (Fin 3)) = 4 by decide]
    omega
  exact Finset.card_le_one.mp hb _ (hdis j hj) _ (hdis k hk)

end R21
