import R21.CPart

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21
variable {K : Type u} [Field K] {U V W : Terms K} {R : Submodule K (Mat K)}
  {J : Finset (Fin 21)}

def GroupsOfThree (V : Terms K) (J : Finset (Fin 21)) : Prop :=
  ∀ i ∈ J, (classAt V J i).card = 3

theorem SliceCover.normal_groups [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) (hg : diagSpace K ≤ R) :
    GroupsOfThree V J := by
  classical
  obtain ⟨A,ha,hn,hR⟩ := h.extra_ray hc hd hr hg
  have hdense := dense_entries hd hg hr A ha hn hR
  let s (k : Option (Fin 3)) := activeAt U J (rays A k)
  have hs (k) : s k ⊆ J := fun i hi => ((active_iff i _).mp hi).1
  have hm (k) : rays A k ∈ R := by
    cases k with
    | none => exact ha
    | some i => exact hg (Submodule.subset_span (Set.mem_range_self i))
  have hne (k) : rays A k ≠ 0 := by
    cases k with
    | none => change A ≠ 0; intro he; exact hn (by rw [he]; exact (diagSpace K).zero_mem)
    | some i =>
      intro he
      have := congrArg (fun M : Mat K => M i i) he
      simpa [rays,axisUnit] using this
  have hrk (k) : (rays A k).rank ≤ 1 := by
    cases k with
    | none => exact hR
    | some i => exact simple_axis i
  have hl (k) : 3 ≤ (s k).card := (h.spend _ (hm k) (hne k) (hrk k)).1
  have hdis (i j k) (hj : i ∈ s j) (hk : i ∈ s k) : j = k :=
    h.sparse hc hd hr hg A ha hn hR i (hs j hj) j k
      ((active_iff i _).mp hj).2 ((active_iff i _).mp hk).2
  obtain ⟨h3,hall⟩ := four_parts s hc hs hl hdis
  have he (k) (i) (hi : i ∈ s k) : imageSpace (V i) = imageSpace (rays A k) :=
    image_eq_of_mem _ _ (hne k) (hrk k) (h.nonzero_V hc hd hr i (hs k hi))
      ((h.spend _ (hm k) (hne k) (hrk k)).2 (h3 k) i hi)
  intro i hi
  obtain ⟨k,hk⟩ := hall i hi
  have eq : classAt V J i = s k := by
    ext j
    rw [class_iff]
    constructor
    · rintro ⟨hj,hji⟩
      obtain ⟨l,hl'⟩ := hall j hj
      have e : l = k := distinct_rays A hdense
        ((he l j hl').symm.trans (hji.trans (he k i hk)))
      rwa [← e]
    · intro hj
      exact ⟨hs k hj,(he k j hj).trans (he k i hk).symm⟩
  rw [eq,h3]

theorem image_mul (P : Mat K) (A : Mat K) :
    imageSpace (P * A) = (imageSpace A).map (mulLeftLinearMap (Fin 3) K P) := by
  apply le_antisymm
  · rintro _ ⟨B,rfl⟩
    exact ⟨_,⟨B,rfl⟩,(Matrix.mul_assoc P A B).symm⟩
  · rintro _ ⟨_,⟨B,rfl⟩,rfl⟩
    exact ⟨B,Matrix.mul_assoc P A B⟩

theorem class_pull (P : (Mat K)ˣ) (V : Terms K) (J : Finset (Fin 21)) (i : Fin 21) :
    classAt (fun j => (↑P⁻¹ : Mat K) * V j) J i = classAt V J i := by
  ext j
  rw [class_iff,class_iff]
  apply and_congr_right
  intro _
  constructor
  · intro he
    have e := congrArg (Submodule.map (mulLeftLinearMap (Fin 3) K (P : Mat K))) he
    simpa only [← image_mul,← Matrix.mul_assoc,Units.mul_inv,one_mul] using e
  · intro he
    rw [image_mul,image_mul,he]

theorem SliceCover.groups [IsAlgClosed K] (h : SliceCover U V W R J)
    (hc : J.card = 12) (hd : finrank K R = 4) (hr : AllReads R) : GroupsOfThree V J := by
  obtain ⟨P,Q,hg⟩ := h.diagonal_section hc hd hr
  have hh := (h.pull P Q).normal_groups hc ((pull_dim R P Q).trans hd) (hr.pull P Q) hg
  intro i hi
  rw [← class_pull P]
  exact hh i hi

end R21
