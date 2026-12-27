import R21.TYBlock
set_option autoImplicit false
set_option maxHeartbeats 650000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

theorem kill_block (hn : η ≠ 0) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y : ProfileCol K) (ha : a ≠ 0) (hy : y ≠ 0)
    (hs : y ⬝ᵥ a ≠ 0) (h : AxisForm d η J a y)
    (i : Fin 21) (hi : d.U i *ᵥ η ∈ Submodule.span K {y})
    (q : ProfileCol K) (hq : q ⬝ᵥ a = 0) :
    trace (d.W i * square J q) = 0 := by
  have hC := square_mem J a y ha hy ht h q (Or.inr hq)
  obtain ⟨k,hk,he⟩ := y_block d η hn J a y hy hs h i hi _ hC
  rw [square,vecMulVec_mul,vecMul_vecMul,Units.inv_mul,vecMul_one,
    vecMulVec_mulVec,op_smul_eq_smul,hq,zero_smul] at hk
  have hk0 := (mul_eq_zero.mp ((smul_eq_zero.mp hk.symm).resolve_right hy)).resolve_right hs
  rw [hk0,zero_mul] at he
  exact he

theorem parallel_from_squares (J : (Mat K)ˣ) (a p s e : ProfileCol K)
    (ha : a ≠ 0) (hp : a ⬝ᵥ p = 0) (hs : s ⬝ᵥ p ≠ 0)
    (he : ∀ q : ProfileCol K, q ⬝ᵥ a = 0 → trace (vecMulVec e s * square J q) = 0) :
    ∃ k : K, e = k • (J.val *ᵥ a) := by
  let z := (↑(J⁻¹) : Mat K) *ᵥ e
  have hq (q : ProfileCol K) (h : a ⬝ᵥ q = 0) : (s ⬝ᵥ q) * (q ⬝ᵥ z) = 0 := by
    have hh := he q (by rwa [dotProduct_comm])
    rw [square,mul_vecMulVec,trace_vecMulVec,vecMulVec_mulVec,op_smul_eq_smul,
      smul_dotProduct,smul_eq_mul,dotProduct_comm e,← dotProduct_mulVec] at hh
    exact hh
  have hpz := (mul_eq_zero.mp (hq p hp)).resolve_left hs
  have horth (q : ProfileCol K) (h : a ⬝ᵥ q = 0) : z ⬝ᵥ q = 0 := by
    rw [dotProduct_comm]
    by_cases hn : s ⬝ᵥ q = 0
    · have hh := hq (p+q) (by rw [dotProduct_add,hp,h,add_zero])
      rw [dotProduct_add,hn,add_zero,add_dotProduct,hpz,zero_add] at hh
      exact (mul_eq_zero.mp hh).resolve_left hs
    exact (mul_eq_zero.mp (hq q h)).resolve_left hn
  have hd := finrank_coordinateHyperplane_add_one a ha
  rw [Fintype.card_fin] at hd
  have h2 : finrank K (coordinateHyperplane a) = 2 := Nat.add_right_cancel hd
  obtain ⟨u,hu,v,hv,hi⟩ := independent_in_plane _ h2.ge
  obtain ⟨k,hk⟩ := two_q_annihilators_detect_line a u v z ha hu hv hi
    (horth u hu) (horth v hv)
  refine ⟨k,?_⟩
  have hh := congrArg (fun b => J.val *ᵥ b) hk
  simpa only [z,mulVec_mulVec,Units.mul_inv,one_mulVec,mulVec_smul] using hh

theorem next_row (c : PhysicalAtom d.rotate) (i : Fin 21) (hi : i ∈ c.support) :
    ∃ e : ProfileCol K, e ≠ 0 ∧ d.W i = vecMulVec e c.last := by
  have hmem : (d.W i)ᵀ ∈ fixedColumnSpace (Q := Fin 3) c.last := by
    apply (transpose_mem_matricesInto_span_iff _ _).mp
    rw [transpose_transpose]
    exact c.V_mem hi
  obtain ⟨e,he⟩ := hmem
  change vecMulVec c.last e = (d.W i)ᵀ at he
  have h : d.W i = vecMulVec e c.last := by rw [← transpose_transpose (d.W i),← he,transpose_vecMulVec]
  refine ⟨e,?_,h⟩
  intro hz
  apply (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl i).2.2
  rw [h,hz,zero_vecMulVec]

theorem sees (d : Alg21 K) (c : PhysicalAtom d.rotate) (x : ProfileCol K) (hx : x ≠ 0) :
    ∃ i ∈ c.support, d.V i *ᵥ x ≠ 0 := by
  by_contra! h
  obtain ⟨r,hr⟩ := exists_dotProduct_eq_one _ c.first_ne_zero
  have he : vecMulVec x r * c.test = 0 := by
    rw [d.exact_formula]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ c.support
    · rw [mul_vecMulVec,h i hi,zero_vecMulVec,trace_zero,mul_zero,zero_smul]
    have h0 : trace (d.U i * c.test) = 0 := not_ne_iff.mp hi
    rw [h0,zero_mul,zero_smul]
  apply mt (outerProduct_eq_zero_iff x c.last).mp (not_or.mpr ⟨hx,c.last_ne_zero⟩)
  ext j k
  have hh := congrFun (congrFun he j) k
  change (vecMulVec x r * vecMulVec c.first c.last) j k = 0 at hh
  rw [vecMulVec_mul_vecMulVec,hr,one_smul] at hh
  exact hh

theorem unique_read (d : Alg21 K) (c : PhysicalAtom d.rotate) (x : ProfileCol K)
    (i : Fin 21) (hi : i ∈ c.support) (s : K) (hs : s ≠ 0)
    (hw : d.W i = vecMulVec (s • x) c.last) :
    ∀ j ∈ c.support, d.V j *ᵥ x ≠ 0 → j = i := by
  intro j hj hne
  by_contra hji
  have h0 := c.weighted_product ⟨i,hi⟩ ⟨j,hj⟩
  rw [if_neg (fun h => hji (congrArg Subtype.val h)),zero_smul] at h0
  have hz : d.V j * d.W i = 0 := (smul_eq_zero.mp h0).resolve_left hi
  rw [hw,mul_vecMulVec,mulVec_smul] at hz
  exact (outerProduct_eq_zero_iff _ _).mp hz |>.elim (smul_ne_zero hs hne) c.last_ne_zero

theorem hp_forces_y (d : Alg21 K) (η : ProfileCol K) (hg : W72Generic d η)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hpair : PairEq d η J a y h f ζ) (hy : y ≠ 0)
    (c : PhysicalAtom d.rotate) (h0 : h ⬝ᵥ c.first = 0)
    (i : Fin 21) (hi : i ∈ c.support) (hread : d.V i *ᵥ (J.val *ᵥ a) ≠ 0) (hn : η ≠ 0) :
    d.U i *ᵥ η ∈ Submodule.span K {y} := by
  obtain ⟨v,hv⟩ := c.U_mem hi
  change vecMulVec c.first v = d.V i at hv
  let x := J.val *ᵥ a
  have hneq : f ⬝ᵥ (d.V i *ᵥ x) ≠ 0 := by
    intro hf0
    have hh : h ⬝ᵥ (d.V i *ᵥ x) = 0 := by
      rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,h0,smul_zero]
    rw [dotProduct_comm] at hf0 hh
    obtain ⟨k,hk⟩ := two_q_annihilators_detect_line η h f (d.V i *ᵥ x)
      hn hpair.1 hpair.2.1 hpair.2.2.1 hh hf0
    have hk0 : k ≠ 0 := by intro he;rw [he,zero_smul] at hk;exact hread hk
    apply avoid_single d η hg i c.first
    · intro w
      rw [← hv,vecMulVec_mulVec,op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hm : k • η ∈ (d.V i).mulVecLin.range := ⟨x,hk⟩
    simpa only [inv_smul_smul₀ hk0] using (d.V i).mulVecLin.range.smul_mem k⁻¹ hm
  have eq (u : ProfileCol K) :
      (y ⬝ᵥ u) * (f ⬝ᵥ (d.V i *ᵥ x)) = (u ⬝ᵥ (d.U i *ᵥ η)) * ζ i := by
    have hz : h ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ u)) = 0 := by
      rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,h0,smul_zero]
    have hh := hpair.2.2.2 i u
    rwa [hz,zero_add] at hh
  obtain ⟨b,hb⟩ := exists_dotProduct_eq_one y hy
  have hz : ζ i ≠ 0 := by
    intro he
    have h := eq b
    rw [he,mul_zero,dotProduct_comm,hb,one_mul] at h
    exact hneq h
  refine Submodule.mem_span_singleton.mpr ⟨(f ⬝ᵥ (d.V i *ᵥ x)) / ζ i,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hz,mul_comm]
  simpa only [single_dotProduct,dotProduct_single,one_mul,mul_one] using eq (Pi.single j 1)

theorem single_read (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : W72Generic d η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (ha : a ≠ 0) (hy : y ≠ 0) (hs : y ⬝ᵥ a ≠ 0)
    (haxis : AxisForm d η J a y) (hpair : PairEq d η J a y h f ζ)
    (b : PhysicalAtom d) (c : PhysicalAtom d.rotate) (hap : a ⬝ᵥ b.first = 0)
    (hp : h ⬝ᵥ c.first = 0) :
    ∃ i ∈ c.support, d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧
      d.U i *ᵥ η ∈ Submodule.span K {y} ∧
      (∃ k : K, k ≠ 0 ∧ d.W i = vecMulVec (k • (J.val *ᵥ a)) c.last) ∧
      ∀ j ∈ c.support, d.V j *ᵥ (J.val *ᵥ a) ≠ 0 → j = i := by
  have hx : J.val *ᵥ a ≠ 0 := fun he =>
    ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (he.trans (mulVec_zero _).symm))
  obtain ⟨i,hi,hr⟩ := sees d c _ hx
  have hiy := hp_forces_y d η hg J a y h f ζ hpair hy c hp i hi hr hn
  obtain ⟨e,he,hw⟩ := next_row c i hi
  have hne := (b.inter_nonempty_iff c).mp (adjacent b c)
  obtain ⟨k,hk⟩ := parallel_from_squares J a b.first c.last e ha hap hne
    (fun q hq => by rw [← hw];exact kill_block hn ht J a y ha hy hs haxis i hiy q hq)
  have hk0 : k ≠ 0 := by intro hz;rw [hz,zero_smul] at hk;exact he hk
  rw [hk] at hw
  exact ⟨i,hi,hr,hiy,⟨k,hk0,hw⟩,unique_read d c _ i hi k hk0 hw⟩

#print axioms single_read
#print axioms sees
#print axioms unique_read
#print axioms parallel_from_squares
#print axioms next_row
end R21.Joint
