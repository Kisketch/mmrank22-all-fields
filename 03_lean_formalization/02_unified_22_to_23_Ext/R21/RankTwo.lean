import R21.MinimalWord

set_option autoImplicit false
set_option maxHeartbeats 1000000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem rank_two_forces_pair [IsAlgClosed K] (alg : Alg21 K)
    (h : alg.NormalizedHyperplaneCore)
    (d₀ : Fin 21 → K)
    (hd₀_memD : d₀ ∈ conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn h.F))
    (h2 : finrank K ((alg.toCoefficients.alphaOn h.F).map (LinearMap.mulRight K d₀)) = 2) :
    Two alg := by
  by_contra hno
  have hl : Fintype.card (Fin 21) = 21 := rfl
  let M := alg.toCoefficients.alphaOn h.F
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
  let E := M.map (LinearMap.mulRight K d₀)
  let J : Set (Fin 21) := {j | d₀ j ≠ 0}
  have hd₀_supp' : {j | d₀ j ≠ 0} = J := rfl
  obtain ⟨η, hη, hF, hgen⟩ := h.generic_column
  have h1 : (1 : Fin 21 → K) ∈ M := h.one_mem
  have ha2 : finrank K (coordinateRestriction M J).range = 2 := by
    rw [finrank_mul_word_eq_restriction _ d₀] at h2
    exact h2
  let d₀_sub : conductor N (alg.toCoefficients.alphaOn (coordinateHyperplane η)) :=
    ⟨d₀, hF ▸ hd₀_memD⟩
  have hmul_dim2 : finrank K ((alg.toCoefficients.alphaOn (coordinateHyperplane η)).map
      (LinearMap.mulRight K d₀_sub.val)) = 2 := by
    change finrank K ((alg.toCoefficients.alphaOn (coordinateHyperplane η)).map
      (LinearMap.mulRight K d₀)) = 2
    rw [← hF]
    change finrank K (M.map (LinearMap.mulRight K d₀)) = 2
    rw [finrank_mul_word_eq_restriction M d₀, hd₀_supp']
    exact ha2
  obtain ⟨F₀, hF₀_dim, hF₀_cols, _⟩ :=
    alg.conductor_support_stationary_columns η hη hgen d₀_sub
  have hF₀_dim2 : finrank K F₀ = 2 := hF₀_dim.trans hmul_dim2
  have hc_cols : ∀ j ∈ J, (alg.U j).transpose ∈ matricesInto (S := Fin 3) F₀ := by
    intro j hj
    apply hF₀_cols j
    rw [← hd₀_supp'] at hj
    exact hj
  have hmul_le_Nsec : M.map (LinearMap.mulRight K d₀) ≤ coordinateSection K N J := by
    rintro _ ⟨m, hm, rfl⟩
    rw [mem_coordinateSection]
    refine ⟨MMRank.mem_conductor.mp hd₀_memD m hm, fun j hj => ?_⟩
    have hj0 : d₀ j = 0 := not_ne_iff.mp hj
    change m j * d₀ j = 0
    rw [hj0, mul_zero]
  have hNsec_eq : finrank K (coordinateSection K N J) =
      finrank K (alg.toCoefficients.supportedTests J) :=
    (alg.supportedTestsEquiv J).symm.finrank_eq
  have hT_ge2 : 2 ≤ finrank K (alg.toCoefficients.supportedTests J) := by
    rw [← hNsec_eq]
    have hmono := Submodule.finrank_mono hmul_le_Nsec
    have hmul_dim2' : finrank K (M.map (LinearMap.mulRight K d₀)) = 2 := by
      rw [finrank_mul_word_eq_restriction M d₀, hd₀_supp']
      exact ha2
    omega
  have hsmall : J.ncard ≤ 6 := by
    by_contra! hlarge
    apply no_local_seven alg h E
    let G : Set (Fin 21) := {j | (alg.U j).transpose ∈ matricesInto (S := Fin 3) F₀}
    have hsub : J ⊆ G := fun j hj => hc_cols j hj
    have hle : J.ncard ≤ G.ncard := Set.ncard_le_ncard hsub (Set.toFinite G)

    have hcap : G.ncard ≤ 7 := ((plane_card_le_seven_unconditional alg hl).1 F₀ hF₀_dim2).1
    have h7 : J.ncard = 7 := by omega
    have hceq : J = G := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hT2 : finrank K (alg.toCoefficients.supportedTests J) = 2 :=
      (alg.seven_plane_supportedTests_dim_range hl F₀ hF₀_dim2 J h7 hc_cols).resolve_left (by omega)
    have hprod : M.map (LinearMap.mulRight K d₀) = coordinateSection K N J := by
      apply Submodule.eq_of_le_of_finrank_eq hmul_le_Nsec
      rw [hNsec_eq, hT2, finrank_mul_word_eq_restriction M d₀, hd₀_supp']
      exact ha2
    have hsec : coordinateSection K E J = coordinateSection K N J := by
      change E = coordinateSection K N J at hprod
      rw [hprod]
      refine le_antisymm (fun x hx => (mem_coordinateSection.mp hx).1) ?_
      exact fun x hx => mem_coordinateSection.mpr ⟨hx,(mem_coordinateSection.mp hx).2⟩
    refine ⟨F₀,J,d₀,hF₀_dim2,h7,hceq,?_,hT2,?_,hd₀_memD,hd₀_supp',hprod,hsec,?_,?_⟩
    · apply Set.Subset.antisymm (alg.visibleTestLabels_subset _)
      intro j hj
      have hdmem : d₀ ∈ N := conductor_le_of_one_mem N M h1 hd₀_memD
      obtain ⟨A, hA⟩ := hdmem
      change alg.toCoefficients.gamma A = d₀ at hA
      refine ⟨A, (Coefficients.mem_supportedTests _ _ _).mpr ?_, ?_⟩
      · intro k hk
        rw [hA]
        by_contra hne
        exact hk (hd₀_supp' ▸ (show k ∈ {l | d₀ l ≠ 0} from hne))
      · rw [hA]
        rw [← hd₀_supp'] at hj
        exact hj

    · intro v hv hall
      apply seven_rows alg hl F₀ hF₀_dim2 v hv
      · change G.ncard = 7; rw [← hceq,h7]
      · change finrank K (alg.toCoefficients.supportedTests G) = 2
        rw [← hceq,hT2]
      · change ∀ x ∈ F₀, vecMulVec x v ∈ alg.toCoefficients.supportedTests G
        rw [← hceq]; exact hall
    · intro v hv
      have hh := (mem_coordinateSection.mp (hmul_le_Nsec hv)).2
      have hfix : coordinateProjection K J v = v := by
        funext k
        by_cases hk : k ∈ J
        · simp [hk]
        · simp [hk,hh k hk]
      rw [hfix];exact hv
    · exact minimal_of_no_two alg h hno d₀ hd₀_memD h2
  have hvis : (alg.visibleTestLabels J).ncard ≤ 6 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset J) (Set.toFinite J)).trans hsmall
  obtain ⟨_, A, _, B, _, hrA, hrB, hcA, hcB, hdis, _, _, _⟩ :=
    alg.six_visible_supported_tests_equal_three_plus_three_span hl J hT_ge2 hvis
  have pt (C : Mat K) (hr : C.rank = 1)
      (hc : {i | alg.toCoefficients.gamma C i ≠ 0}.ncard = 3) :
      IsPointWord M (alg.toCoefficients.gamma C) := by
    obtain ⟨p,s,hp,hs,he,_⟩ := alg.three_term_rank_one_is_physical_atom C hr hc
    subst C
    let a : PhysicalAtom alg := ⟨p,s,hp,hs,hc⟩
    unfold M at h1 ⊢
    rw [hF] at h1 ⊢
    exact a.isPointWord η hη h1
  have pa := pt A hrA hcA
  have pb := pt B hrB hcB
  apply hno
  apply point_pair alg h _ _ (pa.mem_conductor ⟨A,rfl⟩) (pb.mem_conductor ⟨B,rfl⟩) pa pb
  intro hh
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hh
  obtain ⟨i,hi⟩ : ∃ i, alg.toCoefficients.gamma B i ≠ 0 := by
    simpa [funext_iff] using pb.1
  have hz : alg.toCoefficients.gamma A i = 0 :=
    Classical.byContradiction fun ha => Set.disjoint_left.mp hdis ha hi
  exact hi ((congrFun hk i).symm.trans (by rw [Pi.smul_apply,hz,smul_zero]))

#print axioms rank_two_forces_pair
end R21.Pure
