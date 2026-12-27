import R21.RankTwo

set_option autoImplicit false
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem point_or_two [IsAlgClosed K] (d : Alg21 K) (c : d.NormalizedHyperplaneCore)
    (w : Fin 21 → K) (hw : w ∈ conductor d.toCoefficients.gamma.range (d.toCoefficients.alphaOn c.F))
    (hn : w ≠ 0) (m : Fin 21 → K) (hm : m ∈ d.toCoefficients.alphaOn c.F)
    (hm0 : m ≠ 0) (hz : m * w = 0) :
    IsPointWord (d.toCoefficients.alphaOn c.F) w ∨ Two d := by
  let M := d.toCoefficients.alphaOn c.F
  let E := M.map (LinearMap.mulRight K w)
  have hF : finrank K c.F = 2 := by
    have h := c.codim_one
    rw [Fintype.card_fin] at h
    omega
  have hM : finrank K M = 3 := by
    simpa only [Fintype.card_fin,hF] using d.finrank_alphaOn c.F
  let f := (LinearMap.mulRight K w).comp M.subtype
  have hr : f.range = E := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : 1 ≤ finrank K f.ker := by
    let x : M := ⟨m,hm⟩
    have hnx : x ≠ 0 := fun he => hm0 (congrArg Subtype.val he)
    have hle : Submodule.span K {x} ≤ f.ker := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hz
    have hh := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hnx] at hh
  have he := f.finrank_range_add_finrank_ker
  rw [hr,hM] at he
  by_cases h2 : finrank K E = 2
  · exact Or.inr (rank_two_forces_pair d c w hw h2)
  have hmem : w ∈ E := ⟨1,c.one_mem,one_mul w⟩
  have hle : Submodule.span K {w} ≤ E := by rw [Submodule.span_singleton_le_iff_mem]; exact hmem
  have hge := Submodule.finrank_mono hle
  rw [finrank_span_singleton hn] at hge
  have hspan : Submodule.span K {w} = E :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hn];omega)
  left
  refine ⟨hn,fun n hn' => ?_⟩
  have hm' : n*w ∈ E := ⟨n,hn',rfl⟩
  rw [← hspan] at hm'
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm'
  exact ⟨k,hk.symm⟩

theorem point_241 [IsAlgClosed K] (d : Alg21 K)
    (η : ProfileCol K) (hn : η ≠ 0) (u : Fin 21 → Kˣ)
    (c : (d.rescale u).NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (w : Fin 21 → K)
    (hw : w ∈ conductor (d.rescale u).toCoefficients.gamma.range
      ((d.rescale u).toCoefficients.alphaOn c.F))
    (hw0 : w ≠ 0) (m : Fin 21 → K) (hm : m ∈ (d.rescale u).toCoefficients.alphaOn c.F)
    (hm0 : m ≠ 0) (hz : m * w = 0) :
    IsPointWord ((d.rescale u).toCoefficients.alphaOn c.F) w ∧
      ∃ p s, Test d p s ∧ labels d p s = {i | w i ≠ 0} := by
  have hp : IsPointWord ((d.rescale u).toCoefficients.alphaOn c.F) w := by
    rcases point_or_two _ c w hw hw0 m hm hm0 hz with hp|h
    · exact hp
    have h' := h.rescale (fun i => (u i)⁻¹)
    rw [rescale_inverse] at h'
    exact False.elim (h'.not_241 η hn u c hf ht)
  obtain ⟨p,s,hp0,hs0,hg,hU,hcard⟩ := physical_point_word _ rfl c w hw hp
  have htest : Test (d.rescale u) p s := by
    refine ⟨hp0,hs0,?_⟩
    rw [hg]
    exact ⟨hU,hcard⟩
  have hback := htest.rescale (fun i => (u i)⁻¹)
  rw [rescale_inverse] at hback
  refine ⟨hp,p,s,hback,?_⟩
  unfold labels
  rw [← d.gamma_rescale_support u,hg]

#print axioms point_or_two
#print axioms point_241
end R21.Pure
