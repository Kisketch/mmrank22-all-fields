import R21.NoConnected
import R21.WP1B_Tier2_PlaneExtraction
import R21.EightCore
import MMRank.ComponentStability
set_option autoImplicit false
set_option maxRecDepth 20000
open MMRank Matrix Module
open scoped Classical
namespace MMRank.ExactAlgorithm
variable {K I : Type*} [Field K] [Fintype I]
def SevenRowBound (K I : Type*) [Field K] [Fintype I] : Prop :=
  ∀
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (s : Fin 3 → K) (hs : s ≠ 0)
    (hG7 : {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}.ncard = 7)
    (hT2 : finrank K (alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) = 2)
    (hT_cr : ∀ v ∈ F, vecMulVec v s ∈ alg.toCoefficients.supportedTests
      {i : I | (alg.U i).transpose ∈ matricesInto (S := Fin 3) F}) , False

private lemma vecMulVec_mulVec_w52_V21 {P Q : Type*} [Fintype P] [Fintype Q]
    (y : P → K) (r v : Q → K) :
    vecMulVec y r *ᵥ v = (r ⬝ᵥ v) • y := by
  ext i
  simp [mulVec, dotProduct, vecMulVec, mul_comm, mul_left_comm, Finset.mul_sum]

private lemma matrix_mul_vecMulVec_w52_V21 {P Q S : Type*} [Fintype P] [Fintype Q] [Fintype S]
    (B : Matrix P Q K) (p : Q → K) (s : S → K) :
    B * vecMulVec p s = vecMulVec (B *ᵥ p) s := by
  ext a b
  simp [Matrix.mul_apply, mulVec, vecMulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma trace_vecMulVec_w52_V21 {P : Type*} [Fintype P] (a b : P → K) :
    Matrix.trace (vecMulVec a b) = a ⬝ᵥ b := by
  simp [Matrix.trace, vecMulVec, dotProduct]

private lemma transpose_mem_matricesInto_iff_mulVec_V21 {P Q : Type*} [Fintype P] [Fintype Q]
    (F : Submodule K (P → K)) (M : Matrix P Q K) :
    M.transpose ∈ matricesInto (S := Q) F ↔ M.mulVecLin.range ≤ F := by
  rw [mem_matricesInto]
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    exact h ⟨x, by ext p; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    exact h ⟨x, by ext p; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]⟩

private lemma mem_fixedColumnSpace_iff_mulVec_span_V21 {P Q : Type*} [Fintype P] [Fintype Q]
    (p : P → K) (M : Matrix P Q K) :
    M ∈ fixedColumnSpace (Q := Q) p ↔ M.transpose ∈ matricesInto (S := Q) (Submodule.span K {p}) := by
  rw [transpose_mem_matricesInto_iff_mulVec_V21]
  constructor
  · rintro ⟨q, rfl⟩ _ ⟨x, rfl⟩
    change vecMulVec p q *ᵥ x ∈ Submodule.span K {p}
    rw [vecMulVec_mulVec_w52_V21]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton p))
  · intro h
    have hcol : ∀ q : Q, ∃ c : K, M *ᵥ Pi.single q 1 = c • p := by
      intro q
      exact Submodule.mem_span_singleton.mp (h ⟨Pi.single q 1, rfl⟩) |>.imp (fun c hc => hc.symm)
    choose c hc using hcol
    refine ⟨c, ?_⟩
    ext i q
    have hq := congrFun (hc q) i
    simpa [vecMulVec, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using hq.symm

private theorem splitSmallVisibleConnected [IsAlgClosed K]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (F : Submodule K (Fin 3 → K)) (hF : finrank K F = 2)
    (G : Set I) (hG : ∀ i ∈ G, (alg.U i).transpose ∈ matricesInto (S := Fin 3) F)
    (hGle : G.ncard ≤ 6)
    (hT : 2 ≤ finrank K (alg.toCoefficients.supportedTests G)) :
    G.ncard = 6 ∧
      finrank K (alg.toCoefficients.supportedTests G) = 2 ∧
      ∃ A ∈ alg.toCoefficients.supportedTests G,
        ∃ B ∈ alg.toCoefficients.supportedTests G,
          A.rank = 1 ∧ B.rank = 1 ∧
          LinearIndependent K ![A, B] ∧
          alg.toCoefficients.supportedTests G = Submodule.span K {A, B} ∧
          alg.ThreeTermPhysicalAtom A ∧ alg.ThreeTermPhysicalAtom B ∧
          {i | alg.toCoefficients.gamma A i ≠ 0}.ncard = 3 ∧
          {i | alg.toCoefficients.gamma B i ≠ 0}.ncard = 3 ∧
          Disjoint {i | alg.toCoefficients.gamma A i ≠ 0}
            {i | alg.toCoefficients.gamma B i ≠ 0} ∧
          {i | alg.toCoefficients.gamma A i ≠ 0} ∪
            {i | alg.toCoefficients.gamma B i ≠ 0} = G := by
  classical
  have hvis : (alg.visibleTestLabels G).ncard ≤ 6 :=
    (Set.ncard_le_ncard (alg.visibleTestLabels_subset G) (Set.toFinite G)).trans hGle
  obtain ⟨hd, A, hA, B, hB, hrA, hrB, hcA, hcB, hdis, hli, hspan, hcomb⟩ :=
    alg.six_visible_supported_tests_equal_three_plus_three_span hl G hT hvis
  have hVA := alg.three_term_rank_one_is_physical_atom A hrA hcA
  have hVB := alg.three_term_rank_one_is_physical_atom B hrB hcB
  let SA : Set I := {i | alg.toCoefficients.gamma A i ≠ 0}
  let SB : Set I := {i | alg.toCoefficients.gamma B i ≠ 0}
  have hSA_sub : SA ⊆ G := by
    intro i hi
    by_contra hiG
    exact hi ((Coefficients.mem_supportedTests _ _ _).mp hA i hiG)
  have hSB_sub : SB ⊆ G := by
    intro i hi
    by_contra hiG
    exact hi ((Coefficients.mem_supportedTests _ _ _).mp hB i hiG)
  have hunion_sub : SA ∪ SB ⊆ G := Set.union_subset hSA_sub hSB_sub
  have hcard_union : (SA ∪ SB).ncard = 6 := by
    rw [Set.ncard_union_eq hdis (Set.toFinite SA) (Set.toFinite SB), hcA, hcB]
  have hGeq : G.ncard = 6 := by
    have h6 := Set.ncard_le_ncard hunion_sub (Set.toFinite G)
    omega
  have hunion_eq : SA ∪ SB = G :=
    Set.eq_of_subset_of_ncard_le hunion_sub (by omega)
  exact ⟨hGeq, hd, A, hA, B, hB, hrA, hrB, hli, hspan, hVA, hVB, hcA, hcB, hdis, hunion_eq⟩
set_option maxHeartbeats 1200000 in
theorem no_two_dim_component_given_row [IsAlgClosed K] (hrow : SevenRowBound K I)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (h : NormalizedHyperplaneCore alg)
    (hn : ¬ ConnectedSeven21 alg h)
    (c : activeCoordinateComponents (alg.toCoefficients.alphaOn h.F *
      conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn h.F))) :
    finrank K (coordinateRestriction (alg.toCoefficients.alphaOn h.F) c.val).range ≠ 2 := by
  classical
  let M := alg.toCoefficients.alphaOn h.F
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
  let E := M * D
  intro ha2
  obtain ⟨η, hη, hF, hgen⟩ := h.generic_column
  have h1 : (1 : I → K) ∈ M := h.one_mem
  obtain ⟨i, hi_eq⟩ := c.property.1
  have hactive : ∃ w ∈ E, w i ≠ 0 := by
    change i ∈ {j | ∃ w ∈ E, w j ≠ 0}
    rw [← iUnion_activeCoordinateComponents E]
    exact Set.mem_iUnion.mpr ⟨c, hi_eq ▸ mem_coordinateComponent_self E i⟩
  obtain ⟨d₀, hd₀_sec, hd₀_ne, hd₀_supp⟩ :=
    exists_conductor_word_support_component M N h1 i hactive
  have hd₀_supp' : {j | d₀ j ≠ 0} = c.val := by rw [hd₀_supp, hi_eq]
  have hd₀_memD : d₀ ∈ D := (mem_coordinateSection.mp hd₀_sec).1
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
  have hc_cols : ∀ j ∈ c.val, (alg.U j).transpose ∈ matricesInto (S := Fin 3) F₀ := by
    intro j hj
    apply hF₀_cols j
    rw [← hd₀_supp'] at hj
    exact hj
  have hmul_le_Nsec : M.map (LinearMap.mulRight K d₀) ≤ coordinateSection K N c.val := by
    rintro _ ⟨m, hm, rfl⟩
    rw [mem_coordinateSection]
    refine ⟨MMRank.mem_conductor.mp hd₀_memD m hm, fun j hj => ?_⟩
    have hj0 : d₀ j = 0 := (mem_coordinateSection.mp hd₀_sec).2 j (hi_eq ▸ hj)
    change m j * d₀ j = 0
    rw [hj0, mul_zero]
  have hNsec_eq : finrank K (coordinateSection K N c.val) =
      finrank K (alg.toCoefficients.supportedTests c.val) :=
    (alg.supportedTestsEquiv c.val).symm.finrank_eq
  have hT_ge2 : 2 ≤ finrank K (alg.toCoefficients.supportedTests c.val) := by
    rw [← hNsec_eq]
    have hmono := Submodule.finrank_mono hmul_le_Nsec
    have hmul_dim2' : finrank K (M.map (LinearMap.mulRight K d₀)) = 2 := by
      rw [finrank_mul_word_eq_restriction M d₀, hd₀_supp']
      exact ha2
    omega
  have hsmall : c.val.ncard ≤ 6 := by
    by_contra! hlarge
    apply hn
    let G : Set I := {j | (alg.U j).transpose ∈ matricesInto (S := Fin 3) F₀}
    have hsub : c.val ⊆ G := fun j hj => hc_cols j hj
    have hle : c.val.ncard ≤ G.ncard := Set.ncard_le_ncard hsub (Set.toFinite G)

    have hcap : G.ncard ≤ 7 := ((plane_card_le_seven_unconditional alg hl).1 F₀ hF₀_dim2).1
    have h7 : c.val.ncard = 7 := by omega
    have hceq : c.val = G := Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hT2 : finrank K (alg.toCoefficients.supportedTests c.val) = 2 :=
      (alg.seven_plane_supportedTests_dim_range hl F₀ hF₀_dim2 c.val h7 hc_cols).resolve_left (by omega)
    have hprod : M.map (LinearMap.mulRight K d₀) = coordinateSection K N c.val := by
      apply Submodule.eq_of_le_of_finrank_eq hmul_le_Nsec
      rw [hNsec_eq, hT2, finrank_mul_word_eq_restriction M d₀, hd₀_supp']
      exact ha2
    have hsec : coordinateSection K E c.val = coordinateSection K N c.val := by
      refine le_antisymm (inf_le_inf_right _ (mul_conductor_le M N)) ?_
      intro w hw
      refine mem_coordinateSection.mpr ⟨?_,(mem_coordinateSection.mp hw).2⟩
      rw [← hprod] at hw
      obtain ⟨m,hm,rfl⟩ := hw
      exact Submodule.mul_mem_mul hm hd₀_memD
    refine ⟨F₀,c.val,d₀,hF₀_dim2,h7,hceq,?_,hT2,?_,hd₀_memD,hd₀_supp',hprod,hsec,?_,?_⟩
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
      apply hrow alg hl F₀ hF₀_dim2 v hv
      · change G.ncard = 7; rw [← hceq,h7]
      · change finrank K (alg.toCoefficients.supportedTests G) = 2
        rw [← hceq,hT2]
      · change ∀ x ∈ F₀, vecMulVec x v ∈ alg.toCoefficients.supportedTests G
        rw [← hceq]; exact hall
    · intro v hv
      exact hi_eq ▸ coordinateComponent_stable E i v hv
    · intro A hs hsubA hne
      exact (coordinateComponent_minimal E i A hs (hi_eq ▸ hsubA) hne).trans hi_eq
  obtain ⟨hc_card6, _, A, hA, B, hB, _, _, hliAB, _, hAtomA, hAtomB, hSA3, hSB3, hdisj, hunion⟩ :=
    splitSmallVisibleConnected alg hl F₀ hF₀_dim2 c.val hc_cols hsmall hT_ge2
  let SA : Set I := {j | alg.toCoefficients.gamma A j ≠ 0}
  let SB : Set I := {j | alg.toCoefficients.gamma B j ≠ 0}
  have hpoint_of_atom (C : Matrix (Fin 3) (Fin 3) K) (hCT : C ∈ alg.toCoefficients.supportedTests c.val)
      (hAtom : alg.ThreeTermPhysicalAtom C) :
      alg.toCoefficients.gamma C ∈ coordinateSection K D c.val := by
    obtain ⟨p, s, hp, _, _, hUspan, _, _, _⟩ := hAtom
    let SC : Set I := {j | alg.toCoefficients.gamma C j ≠ 0}
    have hSC_sub : SC ⊆ c.val := by
      intro j hj
      by_contra hjc
      exact hj ((Coefficients.mem_supportedTests _ _ _).mp hCT j hjc)
    have hC_ne : alg.toCoefficients.gamma C ≠ 0 := by
      intro hz
      have hC0 : C = 0 := alg.gamma_injective (by simpa using hz)
      have hSempty : {j | alg.toCoefficients.gamma C j ≠ 0} = ∅ := by ext j; simp [hC0]
      have hU_mem : fixedColumnSpace (Q := Fin 3) p = ⊥ := by
        rw [← hUspan, hSempty, Set.image_empty, Submodule.span_empty]
      have hp3 : finrank K (fixedColumnSpace (Q := Fin 3) p) = 3 := by
        rw [finrank_fixedColumnSpace hp, Fintype.card_fin]
      rw [hU_mem, finrank_bot] at hp3
      omega
    obtain ⟨A₀, hA₀_kill, hA₀_one⟩ : ∃ A₀ ∈ matricesKilling (P := Fin 3) h.F,
        alg.toCoefficients.alpha A₀ = 1 := h1
    have hA₀_kill' : A₀ ∈ matricesKilling (P := Fin 3) (coordinateHyperplane η) := by
      have h1' : A₀ ∈ matricesKilling (P := Fin 3) h.F := hA₀_kill
      rwa [hF] at h1'
    obtain ⟨u₀, hu₀⟩ := hyperplaneInput_surjective η hη ⟨A₀, hA₀_kill'⟩
    have hA₀_eq : A₀ = vecMulVec η u₀ := congrArg Subtype.val hu₀.symm
    have hUη_collinear : ∀ j ∈ SC, ∃ k : K, alg.U j *ᵥ η = k • p := by
      intro j hj
      have hjU : alg.U j ∈ fixedColumnSpace (Q := Fin 3) p := by
        rw [← hUspan]; exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hj_mul := (mem_fixedColumnSpace_iff_mulVec_span_V21 p (alg.U j)).mp hjU
      have hk := (transpose_mem_matricesInto_iff_mulVec_V21 (Submodule.span K {p}) (alg.U j)).mp hj_mul
      exact (Submodule.mem_span_singleton.mp (hk ⟨η, rfl⟩)).imp fun c hc => hc.symm
    have hconst : ∀ m ∈ M, ∀ j k, alg.toCoefficients.gamma C j ≠ 0 →
        alg.toCoefficients.gamma C k ≠ 0 → m j = m k := by
      intro m hm j k hj hk
      obtain ⟨A_m, hAm_kill, rfl⟩ := hm
      have hAm_kill' : A_m ∈ matricesKilling (P := Fin 3) (coordinateHyperplane η) := by
        have h1' : A_m ∈ matricesKilling (P := Fin 3) h.F := hAm_kill
        rwa [hF] at h1'
      obtain ⟨u, hu⟩ := hyperplaneInput_surjective η hη ⟨A_m, hAm_kill'⟩
      have hAm_eq : A_m = vecMulVec η u := congrArg Subtype.val hu.symm
      obtain ⟨cj, hcj⟩ := hUη_collinear j hj
      obtain ⟨ck, hck⟩ := hUη_collinear k hk
      have h1j : u₀ ⬝ᵥ (alg.U j *ᵥ η) = 1 := by
        have h := congrFun hA₀_one j
        change trace (alg.U j * A₀) = 1 at h
        rwa [hA₀_eq, matrix_mul_vecMulVec_w52_V21, trace_vecMulVec_w52_V21, dotProduct_comm] at h
      have h1k : u₀ ⬝ᵥ (alg.U k *ᵥ η) = 1 := by
        have h := congrFun hA₀_one k
        change trace (alg.U k * A₀) = 1 at h
        rwa [hA₀_eq, matrix_mul_vecMulVec_w52_V21, trace_vecMulVec_w52_V21, dotProduct_comm] at h
      rw [hcj, dotProduct_smul, smul_eq_mul] at h1j
      rw [hck, dotProduct_smul, smul_eq_mul] at h1k
      have hcjk : cj = ck := by
        have hu₀p : u₀ ⬝ᵥ p ≠ 0 := fun hz => by rw [hz, mul_zero] at h1j; exact zero_ne_one h1j
        exact mul_right_cancel₀ hu₀p (h1j.trans h1k.symm)
      have hm_j : alg.toCoefficients.alpha A_m j = u ⬝ᵥ (alg.U j *ᵥ η) := by
        change trace (alg.U j * A_m) = _
        rw [hAm_eq, matrix_mul_vecMulVec_w52_V21, trace_vecMulVec_w52_V21, dotProduct_comm]
      have hm_k : alg.toCoefficients.alpha A_m k = u ⬝ᵥ (alg.U k *ᵥ η) := by
        change trace (alg.U k * A_m) = _
        rw [hAm_eq, matrix_mul_vecMulVec_w52_V21, trace_vecMulVec_w52_V21, dotProduct_comm]
      rw [hm_j, hm_k, hcj, hck, hcjk]
    have hpt : IsPointWord M (alg.toCoefficients.gamma C) :=
      (isPointWord_iff_constant_on_support M _).mpr ⟨hC_ne, hconst⟩
    rw [mem_coordinateSection]
    refine ⟨hpt.mem_conductor ⟨C, rfl⟩, fun j hj => ?_⟩
    exact (Coefficients.mem_supportedTests _ _ _).mp hCT j hj
  have hgA_mem := hpoint_of_atom A hA hAtomA
  have hgB_mem := hpoint_of_atom B hB hAtomB
  have hli_g : LinearIndependent K ![alg.toCoefficients.gamma A, alg.toCoefficients.gamma B] := by
    rw [linearIndependent_fin2]
    refine ⟨fun hz => by
      have hB0 : B = 0 := alg.gamma_injective (by simpa using hz)
      have hSempty : {j | alg.toCoefficients.gamma B j ≠ 0} = ∅ := by ext j; simp [hB0]
      change {j | alg.toCoefficients.gamma B j ≠ 0}.ncard = 3 at hSB3
      rw [hSempty, Set.ncard_empty] at hSB3; omega, fun r hr => ?_⟩
    have h_non : ∃ j : I, alg.toCoefficients.gamma A j ≠ 0 := by
      by_contra! hzero
      have hSempty : {j | alg.toCoefficients.gamma A j ≠ 0} = ∅ := by ext j; simp [hzero j]
      change {j | alg.toCoefficients.gamma A j ≠ 0}.ncard = 3 at hSA3
      rw [hSempty, Set.ncard_empty] at hSA3; omega
    obtain ⟨j, hjA⟩ := h_non
    have hjB : alg.toCoefficients.gamma B j = 0 := by
      by_contra h; exact Set.disjoint_left.mp hdisj hjA h
    have hj_eq : alg.toCoefficients.gamma A j = r * alg.toCoefficients.gamma B j :=
      (congrFun hr j).symm
    rw [hjB, mul_zero] at hj_eq
    exact hjA hj_eq
  have hr2 : finrank K (Submodule.span K ({alg.toCoefficients.gamma A, alg.toCoefficients.gamma B} :
      Set (I → K))) = 2 := by
    have hr_eq : Set.range (![alg.toCoefficients.gamma A, alg.toCoefficients.gamma B] :
        Fin 2 → I → K) = {alg.toCoefficients.gamma A, alg.toCoefficients.gamma B} := by
      ext v; simp [eq_comm, or_comm]
    rw [← hr_eq, finrank_span_eq_card hli_g, Fintype.card_fin]
  have hdim_N : finrank K (coordinateSection K N c.val) = 2 := by
    rw [hNsec_eq]
    exact (splitSmallVisibleConnected alg hl F₀ hF₀_dim2 c.val hc_cols hsmall hT_ge2).2.1
  have hDE : coordinateSection K D c.val = coordinateSection K N c.val := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact inf_le_inf_right _ (conductor_le_of_one_mem N M h1)
    · have hsp : Submodule.span K ({alg.toCoefficients.gamma A, alg.toCoefficients.gamma B} :
          Set (I → K)) ≤ coordinateSection K D c.val :=
        Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hgA_mem, Set.singleton_subset_iff.mpr hgB_mem⟩)
      have hle1 := Submodule.finrank_mono hsp
      have hle2 : finrank K (coordinateSection K D c.val) ≤ finrank K (coordinateSection K N c.val) :=
        Submodule.finrank_mono (inf_le_inf_right _ (conductor_le_of_one_mem N M h1))
      rw [hr2] at hle1
      rw [hdim_N] at hle2 ⊢
      omega
  have hEsec : coordinateSection K E c.val =
      Submodule.span K ({alg.toCoefficients.gamma A, alg.toCoefficients.gamma B} : Set (I → K)) := by
    have hsp : Submodule.span K ({alg.toCoefficients.gamma A, alg.toCoefficients.gamma B} :
        Set (I → K)) ≤ coordinateSection K D c.val :=
      Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hgA_mem, Set.singleton_subset_iff.mpr hgB_mem⟩)
    have hD_le_E : coordinateSection K D c.val ≤ coordinateSection K E c.val :=
      inf_le_inf_right _ (le_mul_of_one_mem M D h1)
    have hE_le_N : coordinateSection K E c.val ≤ coordinateSection K N c.val :=
      inf_le_inf_right _ (mul_conductor_le M N)
    have hDE_eq : coordinateSection K D c.val = coordinateSection K E c.val := by
      apply Submodule.eq_of_le_of_finrank_eq hD_le_E
      have h1' : finrank K (coordinateSection K D c.val) ≤ finrank K (coordinateSection K E c.val) :=
        Submodule.finrank_mono hD_le_E
      have h2' : finrank K (coordinateSection K E c.val) ≤ finrank K (coordinateSection K N c.val) :=
        Submodule.finrank_mono hE_le_N
      rw [hDE] at h1' ⊢
      rw [hdim_N] at h1' h2' ⊢
      omega
    rw [← hDE_eq, hDE]
    have hsp_le : Submodule.span K ({alg.toCoefficients.gamma A, alg.toCoefficients.gamma B} :
        Set (I → K)) ≤ coordinateSection K N c.val := hsp.trans (hDE.le)
    have hle_sp := Submodule.finrank_mono hsp_le
    exact (Submodule.eq_of_le_of_finrank_eq hsp_le (by rw [hr2, hdim_N])).symm
  have hSA_sub : SA ⊆ c.val := by rw [← hunion]; exact Set.subset_union_left
  have hSA_ne : SA.Nonempty := by
    by_contra h0
    have he : SA = ∅ := Set.not_nonempty_iff_eq_empty.mp h0
    change {j | alg.toCoefficients.gamma A j ≠ 0}.ncard = 3 at hSA3
    change {j | alg.toCoefficients.gamma A j ≠ 0} = ∅ at he
    rw [he, Set.ncard_empty] at hSA3
    omega
  have hSA_stable : ∀ w ∈ E, coordinateProjection K SA w ∈ E := by
    intro w hw
    have hw_c : coordinateProjection K c.val w ∈ coordinateSection K E c.val := by
      rw [mem_coordinateSection]
      refine ⟨hi_eq ▸ coordinateComponent_stable E i w hw, fun j hj => by simp [hj]⟩
    rw [hEsec, Submodule.mem_span_pair] at hw_c
    obtain ⟨r, s, hrs⟩ := hw_c
    have hproj_eq : coordinateProjection K SA w = r • alg.toCoefficients.gamma A := by
      have hproj_c : coordinateProjection K SA w =
          coordinateProjection K SA (coordinateProjection K c.val w) := by
        ext j
        by_cases hj : j ∈ SA
        · simp [hj, hSA_sub hj]
        · simp [hj]
      rw [hproj_c, ← hrs, map_add, map_smul, map_smul]
      have hpa : coordinateProjection K SA (alg.toCoefficients.gamma A) =
          alg.toCoefficients.gamma A := by
        ext j
        by_cases hj : j ∈ SA
        · simp [hj]
        · simp [hj]
          exact not_ne_iff.mp hj |>.symm
      have hpb : coordinateProjection K SA (alg.toCoefficients.gamma B) = 0 := by
        ext j
        by_cases hj : j ∈ SA
        · simp only [coordinateProjection_apply, Set.indicator_of_mem hj]
          by_contra h
          exact Set.disjoint_left.mp hdisj hj h
        · simp [hj]
      rw [hpa, hpb, smul_zero, add_zero]
    rw [hproj_eq]
    exact E.smul_mem r (le_mul_of_one_mem M D h1 (mem_coordinateSection.mp hgA_mem).1)
  have hSA_eq := coordinateComponent_minimal E i SA hSA_stable (hi_eq ▸ hSA_sub) hSA_ne
  have hSA_eq' : SA = c.val := hSA_eq.trans hi_eq
  change {j | alg.toCoefficients.gamma A j ≠ 0}.ncard = 3 at hSA3
  change {j | alg.toCoefficients.gamma A j ≠ 0} = c.val at hSA_eq'
  rw [hSA_eq', hc_card6] at hSA3
  omega
theorem growth_ne_one_given_row [IsAlgClosed K] (hrow : SevenRowBound K I)
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (h : NormalizedHyperplaneCore alg)
    (hn : ¬ ConnectedSeven21 alg h) :
    finrank K (alg.toCoefficients.alphaOn h.F *
      conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn h.F)) ≠
      finrank K (conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn h.F)) + 1 := by
  let M := alg.toCoefficients.alphaOn h.F
  let N := alg.toCoefficients.gamma.range
  let D := conductor N M
  let E := M * D
  intro hgrowth
  obtain ⟨i, hi_active, hi_dim2⟩ := exists_restriction_two_of_growth_one M N h.one_mem hgrowth
  let c : activeCoordinateComponents E :=
    ⟨coordinateComponent E i, coordinateComponent_mem_active E i hi_active⟩
  exact no_two_dim_component_given_row hrow alg hl h hn c hi_dim2


end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm


/-- Unconditional `z ≤ 1` at `r = 21` over any algebraically closed field `K` (`char 0, 2, 3, p`):
    combines `w70_z_le_two_of_core` (`z ≤ 2`), `w70_z_eq_two_forces_common_row_plane_7_or_8`
    (extracting a 7- or 8-label 2D common-row plane from `exists_rank_one_in_dim_five_mat3`),
    `seven_plane_common_row_excluded`, and `eight_plane_common_row_excluded`. -/
theorem z_le_one_given_row {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (hrow : SevenRowBound K I) (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (hl : Fintype.card I = 21)
    (core : alg.NormalizedHyperplaneCore)
    (hsq : SquareDifferentialLength21.SquareFullOnEachSupport alg core) :
    finrank K (conductor (alg.toCoefficients.betaInto core.F) (alg.toCoefficients.alphaOn core.F)) ≤ 1 := by
  have hz2 : finrank K (conductor (alg.toCoefficients.betaInto core.F) (alg.toCoefficients.alphaOn core.F)) ≤ 2 := w70_z_le_two_of_core alg hl core hsq
  by_contra hgt
  have hz_eq2 : finrank K (conductor (alg.toCoefficients.betaInto core.F) (alg.toCoefficients.alphaOn core.F)) = 2 := by omega
  have hZ2 : finrank K (conductor (alg.toCoefficients.betaInto core.F)
      (alg.toCoefficients.alphaOn core.F)) = 2 := hz_eq2
  obtain ⟨F, s, hF, hs, hcard78, hT2, hT_cr⟩ :=
    w70_z_eq_two_forces_common_row_plane_7_or_8 alg hl core hsq hZ2
  rcases hcard78 with h7 | h8
  · exact hrow alg hl F hF s hs h7 hT2 hT_cr
  · exact eight_plane_common_row_excluded alg hl F hF s hs h8 hT2 hT_cr


end MMRank.ExactAlgorithm

namespace R21
open MMRank.ExactAlgorithm
theorem reduced_of_row {K : Type*} [Field K] [IsAlgClosed K] (hrow : MMRank.ExactAlgorithm.SevenRowBound K (Fin 21)) :
    Reduced K := by
  intro a c hsq
  exact ⟨MMRank.ExactAlgorithm.z_le_one_given_row hrow a rfl c hsq,
    MMRank.ExactAlgorithm.growth_ne_one_given_row hrow a rfl c (Outside.no_connected_seven a c)⟩
#print axioms reduced_of_row
end R21

