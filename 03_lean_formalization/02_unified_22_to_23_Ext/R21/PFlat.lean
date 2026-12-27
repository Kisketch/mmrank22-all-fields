import R21.PResidual
import R21.ActualFirstRankSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K]

abbrev Space (K : Type*) := Fin 3 → Mat K
abbrev Fiber (d : Alg21 K) (i : Fin 21) := (d.U i).mulVecLin.range
abbrev Total (d : Alg21 K) := ∀ i, Fiber d i

noncomputable def combine (d : Alg21 K) : Total d →ₗ[K] Space K where
  toFun w p := ∑ i, (w i).val p • d.V i
  map_add' := by intros;funext p;simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros;funext p;simp [smul_smul,Finset.smul_sum]

noncomputable def simple (v : ProfileCol K) (M : Mat K) : Space K := fun p => v p • M

noncomputable def split (d : Alg21 K) (v : ProfileCol K) (M : Mat K) : Total d :=
  fun i => ⟨d.U i *ᵥ (M *ᵥ (d.W i *ᵥ v)),_,rfl⟩

theorem identity (d : Alg21 K) (v : ProfileCol K) (M : Mat K) :
    combine d (split d v M) = simple v M := by
  have h (p q s k : Fin 3) :
      ∑ i, (d.U i p q * d.W i s k) • d.V i =
        (if p = k then (1 : K) else 0) • Matrix.single q s (1 : K) := by
    have hh := d.rotate.rotate.exact_formula (Matrix.single k s 1) (Matrix.single q p 1)
    change Matrix.single q p (1 : K) * Matrix.single k s 1 =
      ∑ i, (trace (d.W i * Matrix.single k s 1) * trace (d.U i * Matrix.single q p 1)) • d.V i at hh
    simp only [trace_mul_single,one_smul,MulOpposite.op_one] at hh
    rw [← show Matrix.single q p (1 : K) * Matrix.single k s 1 =
        (if p = k then (1 : K) else 0) • Matrix.single q s (1 : K) by
      ext x y; simp [Matrix.mul_apply,Matrix.single_apply,ite_and];split_ifs <;> simp_all]
    rw [hh]
    exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm])
  funext p
  change (∑ i, (d.U i *ᵥ (M *ᵥ (d.W i *ᵥ v))) p • d.V i) = v p • M
  calc
    _ = ∑ q, ∑ s, ∑ k, (M q s * v k) • ∑ i, (d.U i p q * d.W i s k) • d.V i := by
      simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_smul,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    _ = _ := by
      simp_rw [h]
      ext x y
      simp [Matrix.sum_apply,Matrix.single_apply,ite_and,mul_comm]

theorem combine_surjective (d : Alg21 K) : Function.Surjective (combine d) := by
  intro X
  refine ⟨∑ j, split d (Pi.single j 1) (X j),?_⟩
  rw [map_sum]
  simp_rw [identity]
  funext p
  simp [Finset.sum_apply,simple,Pi.single_apply]

theorem combine_injective (d : Alg21 K) (hr : ∑ i, (d.U i).rank ≤ 27) :
    Function.Injective (combine d) := by
  have ht : finrank K (Total d) ≤ 27 := by
    simpa only [Total,Fiber,Module.finrank_pi_fintype,Matrix.finrank_range_mulVecLin] using hr
  have hv : finrank K (Space K) = 27 := by simp [Space,Mat,Module.finrank_pi_fintype,Module.finrank_matrix]
  have h := (combine d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (combine_surjective d),finrank_top,hv] at h
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem single_slot (d : Alg21 K) (hr : ∑ i, (d.U i).rank ≤ 27)
    (j : Fin 21) (hj : IsUnit (d.U j)) (v : ProfileCol K) :
    (split d v (d.V j) j).val = v ∧
    ∀ i, i ≠ j → (split d v (d.V j) i).val = 0 := by
  have hv : v ∈ Fiber d j := by
    exact ⟨(↑(hj.unit⁻¹) : Mat K) *ᵥ v,by
      change d.U j *ᵥ _ = v
      rw [mulVec_mulVec,show d.U j * (↑(hj.unit⁻¹) : Mat K) = 1 from hj.unit.mul_inv,one_mulVec]⟩
  let w : Total d := fun i => if he : i = j then ⟨v,he.symm ▸ hv⟩ else 0
  have hw : combine d w = simple v (d.V j) := by
    funext p
    change (∑ i, (w i).val p • d.V i) = _
    rw [Finset.sum_eq_single j]
    · simp [w,simple]
    · intro i _ hi
      simp [w,hi]
    · simp
  have h := combine_injective d hr ((identity d v (d.V j)).trans hw.symm)
  rw [h]
  exact ⟨by simp [w],fun i hi => by simp [w,hi]⟩

theorem no_two_units_at_27 (d : Alg21 K) (hr : ∑ i, (d.U i).rank ≤ 27)
    (i j : Fin 21) (hne : i ≠ j) (hi : IsUnit (d.U i)) (hj : IsUnit (d.U j)) : False := by
  have hw : Function.Injective (d.W i).mulVecLin := by
    intro v w h
    have hv : d.U i *ᵥ (d.V i *ᵥ (d.W i *ᵥ v)) = v := (single_slot d hr i hi v).1
    have hh : d.U i *ᵥ (d.V i *ᵥ (d.W i *ᵥ w)) = w := (single_slot d hr i hi w).1
    change d.W i *ᵥ v = d.W i *ᵥ w at h
    exact hv.symm.trans ((congrArg (fun q => d.U i *ᵥ (d.V i *ᵥ q)) h).trans hh)
  have hsur := LinearMap.surjective_of_injective hw
  have hn := d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl
  apply (hn j).2.1
  ext p q
  obtain ⟨v,hv⟩ := hsur (Pi.single q 1)
  have ht : d.U i *ᵥ (d.V j *ᵥ (d.W i *ᵥ v)) = 0 :=
    (single_slot d hr j hj v).2 i hne
  have hz : d.V j *ᵥ (d.W i *ᵥ v) = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hi) (ht.trans (mulVec_zero _).symm)
  change d.W i *ᵥ v = Pi.single q 1 at hv
  rw [hv,mulVec_single_one] at hz
  exact congrFun hz p

noncomputable def high (d : Alg21 K) : Finset (Fin 21) := Finset.univ.filter fun i => 2 ≤ (d.U i).rank

theorem high_four (d : Alg21 K) : 4 ≤ (high d).card := by
  have lower : 27 ≤ ∑ i, (d.U i).rank := actual_rank_sum_lower d
  let r := fun i => (d.U i).rank
  let b := fun i => 1 + if i ∈ high d then 2 else 0
  have hle (i : Fin 21) : r i ≤ b i := by
    have h := (d.U i).rank_le_card_height
    rw [Fintype.card_fin] at h
    simp [r,b,high]
    split <;> omega
  have hu : ∑ i, b i = 21 + (high d).card * 2 := by
    simp [b,Finset.sum_add_distrib,Finset.sum_ite]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  rw [hu] at he
  change 27 ≤ ∑ i, r i at lower
  by_contra! hsmall
  have hc : (high d).card = 3 := by omega
  have hr : ∑ i, r i = 27 := by omega
  have heq (i : Fin 21) (hi : i ∈ high d) : IsUnit (d.U i) := by
    have heq : r i = b i := by
      by_contra hn
      have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
        ⟨i,Finset.mem_univ _,lt_of_le_of_ne (hle i) hn⟩
      rw [hu,hr,hc] at hh
      omega
    apply (matrix_isUnit_iff_rank_eq_card _).mpr
    change r i = Fintype.card (Fin 3)
    simp [heq,b,hi]
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (show 1 < (high d).card by omega)
  exact no_two_units_at_27 d hr.le i j hne (heq i hi) (heq j hj)

noncomputable def highSpan (d : Alg21 K) : Submodule K (Mat K) :=
  Submodule.span K (d.V '' (↑(high d) : Set (Fin 21)))

theorem four_high_span (d : Alg21 K) : 4 ≤ finrank K (highSpan d) := by
  let J := high d
  let F := highSpan d
  let G := ∀ i : ↥(Jᶜ), Fiber d i.val
  let f : (G × (Fin 3 → F)) →ₗ[K] Space K :=
    { toFun := fun t p => (∑ i : ↥(Jᶜ), (t.1 i).val p • d.V i.val) + (t.2 p).val
      map_add' := by intros; funext p; simp [G,Fiber,Pi.add_apply,add_smul,Finset.sum_add_distrib];abel
      map_smul' := by intros; funext p; simp [G,Fiber,Pi.smul_apply,smul_add,Finset.smul_sum,smul_smul] }
  have hsur : Function.Surjective f := by
    intro X
    obtain ⟨w,rfl⟩ := combine_surjective d X
    have hm (p : Fin 3) : (∑ i ∈ J, (w i).val p • d.V i) ∈ F := by
      apply Submodule.sum_mem
      intro i hi
      exact F.smul_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    refine ⟨⟨fun i => w i.val,fun p => ⟨_,hm p⟩⟩,?_⟩
    funext p
    change (∑ i : ↥(Jᶜ), (w i.val).val p • d.V i.val) +
      (∑ i ∈ J, (w i).val p • d.V i) = ∑ i, (w i).val p • d.V i
    rw [Finset.sum_coe_sort (Jᶜ) (fun i => (w i).val p • d.V i),add_comm,Finset.sum_add_sum_compl]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hsur
  have hv : finrank K (Space K) = 27 := by simp [Space,Mat,Module.finrank_pi_fintype,Module.finrank_matrix]
  have hG : finrank K G ≤ (Jᶜ).card := by
    unfold G Fiber
    rw [Module.finrank_pi_fintype]
    calc
      _ ≤ ∑ _ : ↥(Jᶜ), 1 := by
        apply Finset.sum_le_sum
        intro i _
        have hn := i.property
        simp [J,high] at hn
        rw [Matrix.finrank_range_mulVecLin]
        omega
      _ = _ := by simp
  have hf : finrank K (Fin 3 → F) = 3 * finrank K F := by
    simp [Module.finrank_pi_fintype]
  rw [hv,Module.finrank_prod,hf] at hdim
  have hJ : 4 ≤ J.card := high_four d
  have hcard := Finset.card_add_card_compl J
  rw [Fintype.card_fin] at hcard
  change 4 ≤ finrank K F
  omega

#print axioms four_high_span
#print axioms high_four
#print axioms no_two_units_at_27
#print axioms identity
#print axioms combine_surjective
#print axioms combine_injective
end R21.Flat
