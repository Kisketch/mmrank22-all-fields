import R21.StrictSingleton

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K] {d : Alg21 K}

theorem point_unique {I : Type*} [Fintype I] {M D : Submodule K (I → K)}
    (hd : finrank K D = 2) (he : 2 < finrank K (M * D))
    {w v : I → K} (hw : w ∈ D) (hv : v ∈ D)
    (hp : IsPointWord M w) (hq : IsPointWord M v) :
    ∃ c : K, c • w = v := by
  by_contra hn
  let f : Fin 2 → (I → K) := ![v,w]
  have hi : LinearIndependent K f := by
    rw [linearIndependent_fin2]
    exact ⟨hp.1,fun k hk => hn ⟨k,hk⟩⟩
  have hspan : Submodule.span K (Set.range f) = D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact hv
      · exact hw
    · rw [finrank_span_eq_card hi,Fintype.card_fin,hd]
  have hle : M * D ≤ D := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    rw [← hspan] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      have hh : IsPointWord M (f i) ∧ f i ∈ D := by
        fin_cases i
        · exact ⟨hq,hv⟩
        · exact ⟨hp,hw⟩
      obtain ⟨k,hk⟩ := hh.1.2 x hx
      rw [hk]
      exact D.smul_mem k hh.2
    | zero => simpa using D.zero_mem
    | add a b _ _ ha hb => rw [mul_add];exact D.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm];exact D.smul_mem r ha
  exact he.not_ge ((Submodule.finrank_mono hle).trans hd.le)

theorem Test.point {p s : ProfileCol K} (h : Test d p s)
    (η : ProfileCol K) (hn : η ≠ 0)
    (h1 : (1 : Fin 21 → K) ∈ d.toCoefficients.alphaOn (coordinateHyperplane η)) :
    IsPointWord (d.toCoefficients.alphaOn (coordinateHyperplane η))
      (d.toCoefficients.gamma (vecMulVec p s)) := by
  apply d.isPointWord_of_fixedColumn_support η hn h1 _ _ p h.2.2.1
  intro hz
  have hl := h.2.2.2.1
  rw [hz] at hl
  simp at hl

theorem Two.not_241 (h : Two d) (η : ProfileCol K) (hn : η ≠ 0)
    (u : Fin 21 → Kˣ) (core : (d.rescale u).NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) : profile d η ≠ (2,4,1) := by
  intro ht
  rw [← profile_preserved d η u] at ht
  have ho := core.one_mem
  rw [hf] at ho
  obtain ⟨p,s,q,t,hp,hq,_,hd,_⟩ := h.rescale u
  have h1 := hp.point η hn ho
  have h2 := hq.point η hn ho
  let e := d.rescale u
  have hdim : finrank K (conductor e.toCoefficients.gamma.range
      (e.toCoefficients.alphaOn (coordinateHyperplane η))) = 2 := congrArg Prod.fst ht
  have hg : finrank K ((e.toCoefficients.alphaOn (coordinateHyperplane η)) *
      (conductor e.toCoefficients.gamma.range
      (e.toCoefficients.alphaOn (coordinateHyperplane η)))) = 4 :=
    congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) ht
  obtain ⟨k,hk⟩ := point_unique hdim (by rw [hg];decide)
    (h1.mem_conductor ⟨_,rfl⟩) (h2.mem_conductor ⟨_,rfl⟩) h1 h2
  obtain ⟨i,hi⟩ : ∃ i, e.toCoefficients.gamma (vecMulVec q t) i ≠ 0 := by
    simpa [funext_iff] using h2.1
  have hi' : e.toCoefficients.gamma (vecMulVec p s) i ≠ 0 := by
    intro hz
    apply hi
    exact (congrFun hk i).symm.trans (by rw [Pi.smul_apply,hz,smul_zero])
  exact Set.disjoint_left.mp hd hi' hi

#print axioms point_unique
#print axioms Two.not_241
end R21.Pure
