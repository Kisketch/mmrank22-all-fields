import R21.MixedSub
import R21.GLine05

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm D4R21
open scoped Classical
namespace R21.Outside

theorem two_slots {I K : Type*} [Field K]
    (P : Set I) (hp : P.ncard = 2) (x s f g : Vec K)
    (U V : I → Mat K)
    (h : ∀ i ∈ P, ∃ p q, U i = vecMulVec x p ∧ V i = vecMulVec q s) :
    ∃ u v : Fin 3 → Vec K, u 2 = f ∧ v 2 = g ∧
      ∀ i ∈ P, ∃ k, U i = vecMulVec x (u k) ∧ V i = vecMulVec (v k) s := by
  obtain ⟨i,j,_,he⟩ := Set.ncard_eq_two.mp hp
  have hi : i ∈ P := he.symm ▸ (by simp : i ∈ ({i,j} : Set I))
  have hj : j ∈ P := he.symm ▸ (by simp : j ∈ ({i,j} : Set I))
  obtain ⟨p,q,hp',hq⟩ := h i hi
  obtain ⟨r,t,hr,ht⟩ := h j hj
  refine ⟨![p,r,f],![q,t,g],rfl,rfl,fun l hl => ?_⟩
  rw [he] at hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl
  · exact ⟨0,hp',hq⟩
  · exact ⟨1,hr,ht⟩

theorem three_slots {I K : Type*} [Field K] [Fintype I]
    (P : Set I) (hp : P.ncard = 3) (x r : Vec K) (Y : Mat K)
    (U V : I → Mat K)
    (h : ∀ i ∈ P, ∃ (p q : Vec K) (b : K), U i = vecMulVec x p ∧ V i = vecMulVec q r + b • Y) :
    ∃ (u v : Fin 3 → Vec K) (b : Fin 3 → K),
      ∀ i ∈ P, ∃ k, U i = vecMulVec x (u k) ∧ V i = vecMulVec (v k) r + b k • Y := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card P = 3 by rw [Set.fintypeCard_eq_ncard,hp])
  choose u v b hu hv using fun i : P => h i i.property
  refine ⟨u ∘ e.symm,v ∘ e.symm,b ∘ e.symm, fun i hi => ⟨e ⟨i,hi⟩,?_⟩⟩
  simpa only [Function.comp_apply, e.symm_apply_apply] using And.intro (hu ⟨i,hi⟩) (hv ⟨i,hi⟩)

theorem row_outer {K : Type*} [Field K] {M : Mat K} {r : Vec K}
    (h : M ∈ matricesInto (S := Fin 3) (K ∙ r)) :
    ∃ v : Vec K, M = vecMulVec v r := by
  have ht : M.transpose ∈ fixedColumnSpace (Q := Fin 3) r :=
    (transpose_mem_matricesInto_span_iff r M.transpose).mp
      (by simpa only [transpose_transpose] using h)
  obtain ⟨v,hv⟩ := ht
  change vecMulVec r v = M.transpose at hv
  exact ⟨v, by simpa only [transpose_vecMulVec,transpose_transpose] using congrArg Matrix.transpose hv.symm⟩

theorem proportional_left {K : Type*} [Field K]
    (f p : Vec K) {a b : K} (ha : a ≠ 0) (h : a • p = b • f) :
    p = (b / a) • f := by
  rw [div_eq_mul_inv,mul_comm,← smul_smul,← h,inv_smul_smul₀ ha]

theorem support_restrict {K I : Type*} [Field K] [Fintype I] (V : I → Mat K)
    (M : Set I) (l : I → K) (hsupp : ∀ i, l i ≠ 0 ↔ i ∈ M)
    (a : I → K) :
    ∑ i : M, (l i * a i) • V i = ∑ i, (l i * a i) • V i := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ M)) (by intro i; simp)
      (fun i => (l i * a i) • V i)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hn
  have hz : l i = 0 := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hi,(hsupp i).mp h⟩)
  rw [hz,zero_mul,zero_smul]

theorem relation_restrict {K I : Type*} [Field K] [Fintype I] (V : I → Mat K)
    (M : Set I) (l : I → K) (hsupp : ∀ i, l i ≠ 0 ↔ i ∈ M)
    (hrel : ∀ c : I → K, (∑ i, c i • V i) = 0 ↔ ∃ k : K, k • l = c) :
    ∀ c : M → K, (∑ i : M, c i • V i) = 0 ↔ ∃ k : K, k • (fun i : M => l i) = c := by
  intro c
  let d (i : I) := if h : i ∈ M then c ⟨i,h⟩ else 0
  have he : ∑ i : M, c i • V i = ∑ i, d i • V i := by
    have hs : ∑ i : M, c i • V i = ∑ i : M, d i • V i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [d,i.property]
    rw [hs,← Finset.sum_subtype (Finset.univ.filter (fun i => i ∈ M)) (by intro i; simp)
      (fun i => d i • V i)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hn
    have hm : i ∉ M := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [d,hm]
  rw [he,hrel]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    funext i
    change (k • l) i.val = _
    rw [hk]
    simp [d,i.property]
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    funext i
    by_cases hi : i ∈ M
    · simpa [d,hi] using congrFun hk ⟨i,hi⟩
    · have hl : l i = 0 := by by_contra h; exact hi ((hsupp i).mp h)
      simp [d,hi,hl]

#print axioms relation_restrict
end R21.Outside
