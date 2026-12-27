import R21.D4R21W70MuRankBridge
import R21.D4R21W70ExtraWord
import R21.D4W70NZSupportBound
import R21.SquareDifferentialProductGrowth
set_option autoImplicit false


set_option autoImplicit false

open MMRank Matrix Module
open scoped BigOperators

namespace MMRank.ExactAlgorithm
private abbrev Vec (K : Type*) := Fin 3 → K
private noncomputable abbrev ZSpace {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K) :
    Submodule K (I → K) :=
  conductor (R := K) (A := I → K)
    (alg.toCoefficients.betaInto (coordinateHyperplane η))
    (alg.toCoefficients.alphaOn (coordinateHyperplane η))

theorem w70_Z_basis_span_pair {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I) (η : Vec K)
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    ZSpace alg η = Submodule.span K ({(z 0).val,(z 1).val} : Set (I → K)) := by
  classical
  apply le_antisymm
  · intro w hw
    let wZ : ZSpace alg η := ⟨w,hw⟩
    have hh := congrArg Subtype.val (z.sum_repr wZ)
    simp only [Fin.sum_univ_two,Submodule.coe_add,Submodule.coe_smul] at hh
    exact Submodule.mem_span_pair.mpr ⟨z.repr wZ 0,z.repr wZ 1,hh⟩
  · apply Submodule.span_le.mpr
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl
    · exact (z 0).property
    · exact (z 1).property

/-- The rank-five real coefficient multiplication provides a nonzero
    nonsimple kernel relation. Normalize it into the two-word relation
    m0*z1=m1*z0, and complete the two first words to a spanning triple. -/
theorem w70_actual_rank_five_relation {K I : Type*} [Field K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η))
    (hnz : ∀ a ∈ alg.toCoefficients.alphaOn (coordinateHyperplane η),
      ∀ b ∈ alg.toCoefficients.betaInto (coordinateHyperplane η),
      a*b = 0 → a=0 ∨ b=0)
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hrank5 : finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η) = 5) :
    let M := alg.toCoefficients.alphaOn (coordinateHyperplane η)
    ∃ m₀ ∈ M, ∃ m₁ ∈ M, ∃ m₂ ∈ M,
      m₀ ≠ 0 ∧ LinearIndependent K ![m₀,m₁] ∧
      m₂ ∉ Submodule.span K ({m₀,m₁} : Set (I → K)) ∧
      M = Submodule.span K ({m₀,m₁,m₂} : Set (I → K)) ∧
      m₀ * (z 1).val = m₁ * (z 0).val := by
  classical
  let F := coordinateHyperplane η
  let M := alg.toCoefficients.alphaOn F
  let B := alg.toCoefficients.betaInto F
  let Z := ZSpace alg η
  let read (a : Vec K) := alg.toCoefficients.alpha (hyperplaneInput η a).val
  have hRead (a : Vec K) : read a ∈ M :=
    ⟨(hyperplaneInput η a).val,(hyperplaneInput η a).property,rfl⟩
  have hRead0 : read 0 = 0 := by simp [read]
  have hReadInj : Function.Injective read := by
    intro a b hab
    apply hyperplaneInput_injective η hη
    apply Subtype.ext
    exact alg.alpha_injective hab
  let A := (alg.toCoefficients.beta.comp (matricesInto (S := Fin 3) F).subtype).comp
    (alg.w70ActualMu η z)
  have hArank : finrank K A.range = 5 := by
    change finrank K ((alg.toCoefficients.beta.comp
      (matricesInto (S := Fin 3) (coordinateHyperplane η)).subtype).comp
      (alg.w70ActualMu η z)).range = 5
    rw [alg.w70ActualMu_range_beta_eq_product η hη z]
    exact hrank5
  have hdom : finrank K (Fin 2 → Vec K) = 6 := by
    simp [Module.finrank_pi_fintype,Module.finrank_pi]
  have hdim := A.finrank_range_add_finrank_ker
  change finrank K A.range + finrank K A.ker = finrank K (Fin 2 → Vec K) at hdim
  rw [hArank,hdom] at hdim
  have hAker : A.ker ≠ ⊥ := by
    intro hbot
    rw [hbot,finrank_bot] at hdim
    omega
  obtain ⟨u,hu,hune⟩ := A.ker.ne_bot_iff.mp hAker
  have hsum := LinearMap.mem_ker.mp hu
  change alg.toCoefficients.beta (alg.w70ActualMu η z u).val = 0 at hsum
  rw [alg.w70ActualMu_beta_read,Fin.sum_univ_two] at hsum
  let m₀ := read (u 1)
  let m₁ := -read (u 0)
  have hm₀ : m₀∈M := hRead _
  have hm₁ : m₁∈M := M.neg_mem (hRead _)
  have hrel : m₀*(z 1).val = m₁*(z 0).val := by
    ext i
    have hh := congrFun hsum i
    change read (u 0) i * (z 0).val i + read (u 1) i * (z 1).val i = 0 at hh
    change read (u 1) i * (z 1).val i = -(read (u 0) i) * (z 0).val i
    linear_combination hh
  have hboth : ¬ (m₀=0 ∧ m₁=0) := by
    rintro ⟨h₀,h₁⟩
    apply hune
    funext j
    fin_cases j
    · apply hReadInj
      change read (u 0) = read 0
      rw [hRead0]
      exact neg_eq_zero.mp h₁
    · apply hReadInj
      change read (u 1) = read 0
      rw [hRead0]
      exact h₀
  have hZB : Z ≤ B := conductor_le_of_one_mem B M h1
  have hz0 : (z 0).val ≠ 0 := fun hz => z.ne_zero 0 (Subtype.ext hz)
  have hz1 : (z 1).val ≠ 0 := fun hz => z.ne_zero 1 (Subtype.ext hz)
  have hm₀ne : m₀ ≠ 0 := by
    intro hzero
    have hp : m₁*(z 0).val = 0 := by rw [← hrel,hzero,zero_mul]
    exact hboth ⟨hzero,(hnz m₁ hm₁ _ (hZB (z 0).property) hp).resolve_right hz0⟩
  have hli : LinearIndependent K ![m₀,m₁] := by
    apply (LinearIndependent.pair_iff' hm₀ne).mpr
    intro c hc
    have hp : m₀*((z 1).val - c • (z 0).val) = 0 := by
      rw [mul_sub,mul_smul_comm,hrel,← hc,smul_mul_assoc,sub_self]
    have hzB := B.sub_mem (hZB (z 1).property) (B.smul_mem c (hZB (z 0).property))
    have hh := (hnz m₀ hm₀ _ hzB hp).resolve_left hm₀ne
    have hZEq : z 1 = c • z 0 := Subtype.ext (sub_eq_zero.mp hh)
    have bad := congrArg (fun x : Z => z.repr x 1) hZEq
    simp at bad
  have hMdim : finrank K M = 3 := by
    have hh := finrank_coordinateHyperplane_add_one η hη
    change finrank K F + 1 = Fintype.card (Fin 3) at hh
    simp only [Fintype.card_fin] at hh
    have hFdim : finrank K F = 2 := by omega
    change finrank K (alg.toCoefficients.alphaOn F) = 3
    rw [alg.finrank_alphaOn,hFdim]
    decide
  let L := Submodule.span K ({m₀,m₁} : Set (I → K))
  have hLle : L ≤ M := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> assumption
  have hLdim : finrank K L = 2 := by
    have hrange : Set.range (![m₀,m₁] : Fin 2 → (I → K)) = {m₀,m₁} := by
      ext x
      simp [eq_comm,or_comm]
    have hh := finrank_span_eq_card hli
    rw [hrange,Fintype.card_fin] at hh
    exact hh
  have hLne : L ≠ M := by intro hh; rw [hh,hMdim] at hLdim; omega
  obtain ⟨m₂,hm₂,hm₂out⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hLle hLne)
  have hspan : M=Submodule.span K ({m₀,m₁,m₂} : Set (I → K)) := by
    have hTdim : finrank K (Submodule.span K ({m₀,m₁,m₂} : Set (I → K))) = 3 := by
      have heq : ({m₀,m₁,m₂} : Set (I → K)) = insert m₂ {m₀,m₁} := by
        ext x
        simp [or_comm,or_assoc,or_left_comm]
      rw [heq,Submodule.span_insert,sup_comm]
      change finrank K ↥(L ⊔ Submodule.span K {m₂}) = 3
      rw [Submodule.finrank_sup_span_singleton hm₂out,hLdim]
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · rw [hTdim,hMdim]
  exact ⟨m₀,hm₀,m₁,hm₁,m₂,hm₂,hm₀ne,hli,hm₂out,hspan,hrel⟩

end MMRank.ExactAlgorithm


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped BigOperators

theorem w70_actual_rank_five_NZ_le_fourteen
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore) (hF : h.F = coordinateHyperplane η)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hzdim : finrank K (ZSpace alg η) = 2)
    (z : Module.Basis (Fin 2) K (ZSpace alg η))
    (hrank5 : finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η) = 5) :
    finrank K (alg.toCoefficients.gamma.range * ZSpace alg η) ≤ 14 := by
  classical
  let M := alg.toCoefficients.alphaOn (coordinateHyperplane η)
  let B := alg.toCoefficients.betaInto (coordinateHyperplane η)
  let Z := ZSpace alg η
  let N := alg.toCoefficients.gamma.range
  have hZpos : 1 ≤ finrank K (conductor (alg.toCoefficients.betaInto h.F)
      (alg.toCoefficients.alphaOn h.F)) := by
    rw [hF]
    change 1 ≤ finrank K (ZSpace alg η)
    omega
  obtain ⟨zRead,hzRead,hzRead0,hSupp,_⟩ :=
    D4W70NZSupportBound.finrank_N_mul_Z_add_six_le_support_card alg h hsquare hZpos
  rw [hF] at hzRead hSupp
  change zRead ∈ Z at hzRead
  let T := SquareDifferentialGenericFull.conductorSupport zRead
  change finrank K (N*Z) + 6 ≤ T.card at hSupp
  change finrank K (N*Z) ≤ 14
  by_cases hsmall : T.card < 21
  · omega
  have hTcard : T.card = Fintype.card I := by
    rw [hl]
    have hh := Finset.card_le_univ T
    rw [hl] at hh
    omega
  have hTfull : T = Finset.univ := Finset.eq_univ_of_card T hTcard
  have hReadFull (i : I) : zRead i ≠ 0 :=
    (SquareDifferentialGenericFull.mem_conductorSupport zRead i).mp
      (by change i ∈ T; rw [hTfull]; exact Finset.mem_univ _)
  have hZspan : Z = Submodule.span K ({(z 0).val,(z 1).val} : Set (I → K)) :=
    alg.w70_Z_basis_span_pair η z
  have hFull (i : I) : (z 0).val i ≠ 0 ∨ (z 1).val i ≠ 0 := by
    by_contra! hzero
    obtain ⟨a,b,hh⟩ := Submodule.mem_span_pair.mp (hZspan ▸ hzRead)
    have he := congrFun hh i
    simp [hzero.1,hzero.2] at he
    exact hReadFull i he.symm
  have h1 := h.one_mem
  have hnz := h.restricted_nz
  rw [hF] at h1 hnz
  obtain ⟨m₀,hm₀,m₁,hm₁,m₂,hm₂,hm₀ne,_,hm₂out,hMspan,hrel⟩ :=
    alg.w70_actual_rank_five_relation η hη h1 hnz z hrank5
  let w : I → K := fun i =>
    if (z 0).val i = 0 then m₁ i / (z 1).val i else m₀ i / (z 0).val i
  have h₀ : m₀ = w*(z 0).val := by
    funext i
    by_cases hi : (z 0).val i = 0
    · have hz1 := (hFull i).resolve_left (not_not.mpr hi)
      have hh := congrFun hrel i
      change m₀ i*(z 1).val i = m₁ i*(z 0).val i at hh
      rw [hi,mul_zero] at hh
      have hm0 := (mul_eq_zero.mp hh).resolve_right hz1
      change m₀ i = w i * (z 0).val i
      rw [hi,mul_zero,hm0]
    · change m₀ i = w i*(z 0).val i
      dsimp only [w]
      rw [if_neg hi]
      field_simp
  have h₁ : m₁ = w*(z 1).val := by
    funext i
    by_cases hi : (z 0).val i = 0
    · have hz1 := (hFull i).resolve_left (not_not.mpr hi)
      change m₁ i = w i*(z 1).val i
      dsimp only [w]
      rw [if_pos hi]
      field_simp
    · change m₁ i = w i*(z 1).val i
      dsimp only [w]
      rw [if_neg hi]
      have hh := congrFun hrel i
      change m₀ i*(z 1).val i = m₁ i*(z 0).val i at hh
      field_simp [hi]
      linear_combination -hh
  have hMZ_le : M*Z ≤ B := mul_conductor_le _ _
  have hBdim := (alg.second_conductor_product_bounds_of_normalized_core h).1
  rw [hF] at hBdim
  change finrank K B = 6 at hBdim
  have hMZne : M*Z ≠ B := by
    intro heq
    change finrank K (M*Z) = 5 at hrank5
    rw [heq,hBdim] at hrank5
    omega
  obtain ⟨b,hb,hbout⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hMZ_le hMZne)
  have hOrth : M*B ≤ coordinateOrthogonal N := alg.restricted_product_le_orthogonal _
  obtain ⟨hvOrth,hvOut⟩ := MMRank.W70.extra_word_from_scaled_relation
    M B N Z rfl h1 hnz hOrth m₀ m₁ m₂ (z 0).val (z 1).val w b
      hm₀ hm₀ne hm₁ hm₂ hm₂out hMspan (z 0).property (z 1).property
      hZspan h₀ h₁ hb hbout
  let v := w*b
  let rest := SquareDifferentialRankBridge.labelRestrict
    (Subtype.val : ↥(SquareDifferentialGenericFull.conductorSupport zRead) → I) (K := K)
  have hsq := hsquare zRead (by rw [hF]; exact hzRead) hzRead0
  rw [hF] at hsq
  change finrank K (M.map rest*M.map rest) = 6 at hsq
  have hmul : M.map rest*M.map rest ≤ (M*M).map rest := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,rfl⟩
  have hM2 : 6 ≤ finrank K (M*M) := by
    have hh := (Submodule.finrank_mono hmul).trans (Submodule.finrank_map_le rest (M*M))
    rw [hsq] at hh
    exact hh
  have hOrth2 : M*M ≤ coordinateOrthogonal (Z*N) :=
    alg.second_conductor_product_orthogonal_square _
  have hsub : (M*M) ⊔ Submodule.span K {v} ≤ coordinateOrthogonal (Z*N) := by
    apply sup_le hOrth2
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hvOrth
  have hh := Submodule.finrank_mono hsub
  rw [Submodule.finrank_sup_span_singleton hvOut,finrank_coordinateOrthogonal,
    mul_comm Z N,hl] at hh
  change finrank K (M*M)+1 ≤ 21 - finrank K (N*Z) at hh
  omega

/-- Actual strict inequality of the exchanged-index rank and the true
    product dimension, the W70 Sections 2 and 2.1 conclusion at length 21. -/
theorem w70ActualPhi_rank_strict
    {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (η : Vec K) (hη : η ≠ 0) (hl : Fintype.card I = 21)
    (h : alg.NormalizedHyperplaneCore) (hF : h.F = coordinateHyperplane η)
    (hsquare : SquareDifferentialLength21.SquareFullOnEachSupport alg h)
    (hzdim : finrank K (ZSpace alg η) = 2)
    (z : Module.Basis (Fin 2) K (ZSpace alg η)) :
    finrank K (alg.w70Phi η (fun j => z j)).range <
      finrank K (alg.toCoefficients.alphaOn (coordinateHyperplane η) * ZSpace alg η) := by
  let M := alg.toCoefficients.alphaOn (coordinateHyperplane η)
  let Z := ZSpace alg η
  have hZdim' : 2 ≤ finrank K (conductor (alg.toCoefficients.betaInto h.F)
    (alg.toCoefficients.alphaOn h.F)) := by rw [hF]; exact Nat.le_of_eq hzdim.symm
  have hg := SquareDifferentialProductGrowth.actual_second_conductor_growth alg h hsquare hZdim'
  rw [hF] at hg
  change finrank K Z + 3 ≤ finrank K (M*Z) at hg
  have hUpper := (alg.second_conductor_product_bounds_of_normalized_core h).2.2
  rw [hF] at hUpper
  change finrank K (M*Z) ≤ 6 at hUpper
  have hzNe : conductor (alg.toCoefficients.betaInto h.F) (alg.toCoefficients.alphaOn h.F) ≠ ⊥ := by
    intro hb
    rw [hb,finrank_bot] at hZdim'
    omega
  have hphi := alg.w70_phi_rank_le_five η h hF hsquare hl hzNe (fun j => z j)
  by_cases h5 : finrank K (M*Z) = 5
  · have hNZ := alg.w70_actual_rank_five_NZ_le_fourteen η hη hl h hF hsquare hzdim z h5
    have hφ := alg.w70_phi_rank_bound η (fun j => z j)
    change 3 * finrank K (alg.w70Phi η (fun j => z j)).range ≤
      finrank K (alg.toCoefficients.gamma.range * Z) at hφ
    change finrank K (alg.toCoefficients.gamma.range * Z) ≤ 14 at hNZ
    change finrank K (alg.w70Phi η (fun j => z j)).range < finrank K (M*Z)
    omega
  · change finrank K (alg.w70Phi η (fun j => z j)).range < finrank K (M*Z)
    change finrank K Z = 2 at hzdim
    omega

end MMRank.ExactAlgorithm
