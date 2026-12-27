import R21.LocalSeven

set_option autoImplicit false
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem minimal_of_no_two (d : Alg21 K) (c : d.NormalizedHyperplaneCore)
    (hno : ¬ Two d) (w : Fin 21 → K)
    (hw : w ∈ conductor d.toCoefficients.gamma.range (d.toCoefficients.alphaOn c.F))
    (h2 : finrank K ((d.toCoefficients.alphaOn c.F).map (LinearMap.mulRight K w)) = 2) :
    let M := d.toCoefficients.alphaOn c.F
    let E := M.map (LinearMap.mulRight K w)
    let G := {j | w j ≠ 0}
    ∀ A : Set (Fin 21), (∀ v ∈ E, coordinateProjection K A v ∈ E) →
      A ⊆ G → A.Nonempty → A = G := by
  intro M E G A hs hsub hne
  by_contra hneq
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,hja⟩ : ∃ j ∈ G, j ∉ A := by
    by_contra! hh
    exact hneq (Set.Subset.antisymm hsub (fun j hj => hh j hj))
  let v := coordinateProjection K A w
  let z := w - v
  have hwi : w i ≠ 0 := hsub hi
  have hwj : w j ≠ 0 := hj
  have hvi : v i = w i := by simp [v,hi]
  have hvj : v j = 0 := by simp [v,hja]
  have hzi : z i = 0 := by simp [z,hvi]
  have hzj : z j = w j := by simp [z,hvj]
  have hvn : v ≠ 0 := fun eq => hwi (hvi.symm.trans (congrFun eq i))
  have hzn : z ≠ 0 := fun eq => hwj (hzj.symm.trans (congrFun eq j))
  have hzs : z ∉ Submodule.span K {v} := by
    intro hh
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hh
    apply hwj
    rw [← hzj,← hr,Pi.smul_apply,hvj,smul_zero]
  have hwE : w ∈ E := ⟨1,c.one_mem,one_mul w⟩
  have hv : v ∈ E := hs w hwE
  have hz : z ∈ E := E.sub_mem hwE hv
  have hli : LinearIndependent K ![z,v] := by
    rw [linearIndependent_fin2]
    exact ⟨hvn,fun k hk => hzs (Submodule.mem_span_singleton.mpr ⟨k,hk⟩)⟩
  have heq : Submodule.span K (Set.range ![z,v]) = E := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨l,rfl⟩
      fin_cases l
      · exact hz
      · exact hv
    · rw [finrank_span_eq_card hli,Fintype.card_fin];exact h2.symm
  have muls (m : Fin 21 → K) (hm : m ∈ M) :
      ∃ a b : K, m * z = a • z ∧ m * v = b • v := by
    have hmem : m*w ∈ E := ⟨m,hm,rfl⟩
    have hp : m*w ∈ Submodule.span K {z,v} := by
      rw [← heq] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨l,rfl⟩
      fin_cases l <;> simp
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hp
    refine ⟨a,b,?_ ,?_⟩
    all_goals
      funext k
      have eq := congrFun he k
      by_cases hk : k ∈ A
      · simp [z,v,hk] at eq ⊢ <;> exact eq.imp Eq.symm id
      · simp [z,v,hk] at eq ⊢ <;> exact eq.imp Eq.symm id
  have pv : IsPointWord M v := ⟨hvn,fun m hm => by
    obtain ⟨a,b,_,h⟩ := muls m hm
    exact ⟨b,h⟩⟩
  have pz : IsPointWord M z := ⟨hzn,fun m hm => by
    obtain ⟨a,b,h,_⟩ := muls m hm
    exact ⟨a,h⟩⟩
  have hle : E ≤ d.toCoefficients.gamma.range := by
    rintro _ ⟨m,hm,rfl⟩
    exact MMRank.mem_conductor.mp hw m hm
  exact hno (point_pair d c v z (pv.mem_conductor (hle hv))
    (pz.mem_conductor (hle hz)) pv pz hzs)

#print axioms minimal_of_no_two
end R21.Pure
