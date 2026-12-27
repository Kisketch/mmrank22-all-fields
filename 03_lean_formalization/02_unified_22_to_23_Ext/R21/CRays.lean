import R21.CTransport

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {R : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

theorem dense_entries (hd : finrank K R = 4) (hg : diagSpace K ≤ R) (h : AllReads R)
    (A : Mat K) (ha : A ∈ R) (hn : A ∉ diagSpace K) (hr : A.rank ≤ 1) :
    ∀ i j, A i j ≠ 0 := by
  have ht : AllReads (transposeSpace R) := by
    intro v hv
    rw [trans_twice]
    exact (h v hv).symm
  have hdt : diagSpace K ≤ transposeSpace R := by
    intro X hx
    apply hg
    apply (diag_mem Xᵀ).mpr
    exact fun i j hij => (diag_mem _).mp hx j i (Ne.symm hij)
  have hat : Aᵀ ∈ transposeSpace R := by change (Aᵀ)ᵀ ∈ R; rwa [Matrix.transpose_transpose]
  have hnt : Aᵀ ∉ diagSpace K := fun he => hn ((diag_mem _).mpr
    (fun i j hij => (diag_mem _).mp he j i (Ne.symm hij)))
  intro i j hz
  obtain ⟨k,_,hk⟩ := off_column hd hg h A ha hn j
  obtain ⟨l,_,hl⟩ := off_column ((trans_dim R).trans hd) hdt ht Aᵀ hat hnt i
  change A i l ≠ 0 at hl
  have he := minor_two_eq_zero_of_rank_le_one A hr i k j l
  rw [hz,zero_mul,zero_sub,neg_eq_zero] at he
  exact mul_ne_zero hl hk he

theorem ray_unique (hd : finrank K R = 4) (hg : diagSpace K ≤ R) (h : AllReads R)
    (A : Mat K) (ha : A ∈ R) (hn : A ∉ diagSpace K) (hr : A.rank ≤ 1)
    (B : Mat K) (hb : B ∈ R) (hb' : B ∉ diagSpace K) (hbr : B.rank ≤ 1) :
    ∃ c : K, c • A = B := by
  obtain ⟨c,hc⟩ := diag_extend hd hg A ha hn B hb
  have he (i j : Fin 3) (hij : i ≠ j) : B i j = c * A i j := by
    have hh := (diag_mem _).mp hc i j hij
    simpa only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_eq_zero] using hh
  have hne := dense_entries hd hg h B hb hb' hbr
  refine ⟨c,?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    have hex : ∀ a : Fin 3, ∃ b d : Fin 3, a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide
    obtain ⟨b,d,hib,hid,hbd⟩ := hex i
    change c * A i i = B i i
    apply mul_right_cancel₀ (hne b d)
    rw [sub_eq_zero.mp (minor_two_eq_zero_of_rank_le_one B hbr i b i d),
      he b d hbd,he i d hid,he b i (Ne.symm hib)]
    have hh := minor_two_eq_zero_of_rank_le_one A hr i b i d
    linear_combination c^2 * hh
  · exact (he i j hij).symm

theorem diag_ray (A : Mat K) (ha : A ∈ diagSpace K) (hr : A.rank ≤ 1)
    (i : Fin 3) (hi : A i i ≠ 0) : A = A i i • axisUnit K i := by
  have h := (diag_mem _).mp ha
  ext j k
  by_cases hj : j = k
  · subst k
    by_cases hij : i = j
    · subst j; simp [axisUnit]
    · have he := minor_two_eq_zero_of_rank_le_one A hr i j i j
      rw [h i j hij,zero_mul,sub_zero] at he
      have hz := (mul_eq_zero.mp he).resolve_left hi
      simp [hz,axisUnit,Matrix.single_apply,hij]
  · simp [h j k hj,axisUnit,Matrix.single_apply]
    grind

theorem SliceCover.extra_ray [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) (hg : diagSpace K ≤ R) :
    ∃ A ∈ R, A ∉ diagSpace K ∧ A.rank ≤ 1 := by
  have ha : axisUnit K 0 ∈ R := hg (Submodule.subset_span (Set.mem_range_self _))
  have he : ∃ i ∈ J, trace (U i * axisUnit K 0) ≠ 0 := by
    by_contra! hh
    have e := h _ ha 1
    rw [one_mul,Finset.sum_eq_zero (fun i hi => by rw [hh i hi,zero_mul,zero_smul])] at e
    have := congrArg (fun M : Mat K => M 0 0) e
    simpa [axisUnit] using this
  obtain ⟨i,hi,hne⟩ := he
  obtain ⟨T,ht,_,hz,_,A,hA,hR,hUnit⟩ := h.section hc hd hr i hi
  by_contra! hn
  have hdg (j : Fin 3) : A j ∈ diagSpace K := by
    by_contra hh
    exact (hn _ (ht (hA j)) hh).not_ge (hR j)
  have hzero (j : Fin 3) : A j 0 0 = 0 := by
    by_contra h0
    have hx := hz _ (hA j)
    rw [diag_ray _ (hdg j) (hR j) 0 h0, Matrix.mul_smul, trace_smul, smul_eq_mul] at hx
    exact mul_ne_zero h0 hne hx
  let v : Fin 3 → K := Pi.single 0 1
  have hv : v ≠ 0 := by simp [v]
  apply unit_nonzero hUnit.unit v hv
  change (∑ j, A j) *ᵥ v = 0
  rw [Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro j _
  funext k
  by_cases hk : k = 0
  · subst k; simp [v,hzero]
  · simp [v,(diag_mem _).mp (hdg j) k 0 hk]

end R21
