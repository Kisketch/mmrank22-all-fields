import R21.PKernel
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Pure
variable {K : Type*} [Field K]

theorem pair_null (P : Submodule K (Mat K)) (hd : finrank K P = 2)
    (hk : ∀ v, (∀ M ∈ P, M *ᵥ v = 0) → v = 0)
    (A B : Mat K) (ha : A ∈ P) (hb : B ∈ P)
    (hli : LinearIndependent K ![A,B]) (v : ProfileCol K)
    (hA : A *ᵥ v = 0) (hB : B *ᵥ v = 0) : v = 0 := by
  have hsp : Submodule.span K (Set.range ![A,B]) = P := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i <;> assumption
    · rw [finrank_span_eq_card hli,Fintype.card_fin,hd]
  apply hk v
  intro M hM
  rw [← hsp] at hM
  induction hM using Submodule.span_induction with
  | mem X hx => obtain ⟨i,rfl⟩ := hx;fin_cases i <;> assumption
  | zero => exact zero_mulVec _
  | add X Y _ _ h1 h2 => rw [add_mulVec,h1,h2,add_zero]
  | smul r X _ hh => rw [smul_mulVec,hh,smul_zero]

theorem complete_pair (P : Submodule K (Mat K)) (hd : finrank K P = 2)
    (B : Mat K) (hb : B ∈ P) (hb0 : B ≠ 0) :
    ∃ A ∈ P, LinearIndependent K ![A,B] := by
  have hex : ¬ P ≤ Submodule.span K {B} := by
    intro h
    have hdim := Submodule.finrank_mono h
    rw [hd,finrank_span_singleton hb0] at hdim
    omega
  obtain ⟨A,ha,h⟩ : ∃ A ∈ P, A ∉ Submodule.span K {B} := by
    by_contra! hh
    exact hex (fun A hA => hh A hA)
  refine ⟨A,ha,?_⟩
  rw [linearIndependent_fin2]
  exact ⟨hb0,fun k hk => h (Submodule.mem_span_singleton.mpr ⟨k,hk⟩)⟩

theorem pencil_members (d : Alg21 K)
    (η : ProfileCol K) (hn : η ≠ 0)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1))
    (hbig : 2 ≤ finrank K (pencil d η)) :
    ∃ (J : (Mat K)ˣ) (a y : ProfileCol K), a ≠ 0 ∧ y ≠ 0 ∧
      J.val ∈ pencil d η ∧ vecMulVec (J.val *ᵥ a) y ∈ pencil d η := by
  let P := pencil d η
  have hsec : finrank K (second d η) = 1 :=
    congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) ht
  have he : (profile d η).2.1 = 4 := by rw [ht]
  have hE : finrank K (envelope d η) = 4 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans he
  have hp : finrank K P = 2 := le_antisymm (pencil_small d η hn hsec) hbig
  have hk := pencil_kernel d η hn c hf hsec
  have hs (A : Mat K) (hA : A ∈ P) : ∀ M ∈ envelope d η, (M*A).IsSymm :=
    fun M hM => pencil_symm d η hn M hM A hA
  obtain ⟨B,hB,hB0⟩ := P.ne_bot_iff.mp (by intro h; rw [h,finrank_bot] at hp;omega)
  obtain ⟨A,hA,hAB⟩ := complete_pair P hp B hB hB0
  have hlin : ∀ a b : K, a • A + b • B = 0 → a = 0 ∧ b = 0 := by
    rw [LinearIndependent.pair_iff] at hAB
    exact hAB
  obtain ⟨x,y,r,s,hx,hy,hxy⟩ := find_rank_one A B (pair_null P hp hk A B hA hB hAB)
    hlin _ hE (hs A hA) (hs B hB)
  let R := vecMulVec x y
  have hR : R ∈ P := by unfold R; rw [hxy]; exact P.add_mem (P.smul_mem r hA) (P.smul_mem s hB)
  have hR0 : R ≠ 0 := fun e => (outerProduct_eq_zero_iff x y).mp e |>.elim hx hy
  obtain ⟨D,hD,hDR⟩ := complete_pair P hp R hR hR0
  have hker (v : ProfileCol K) (hv : D *ᵥ v = 0) (hz : y ⬝ᵥ v = 0) : v = 0 := by
    apply pair_null P hp hk D R hD hR hDR v hv
    rw [show R = vecMulVec x y from rfl,vecMulVec_mulVec,op_smul_eq_smul,hz,zero_smul]
  have hu : ∃ J : (Mat K)ˣ, J.val ∈ P := by
    rcases unit_or_rectangle D x y hx hy hker _ (hs D hD) (hs R hR) with h|h|h
    · exact ⟨h.unit,by rw [h.unit_spec];exact hD⟩
    · exact ⟨h.unit,by rw [h.unit_spec];exact P.add_mem hD hR⟩
    · obtain ⟨H,z,t,hh,hi,hz,ht'⟩ := h
      exact (no_rectangle d η hn c hf he H hh z t hi hz ht').elim
  obtain ⟨J,hJ⟩ := hu
  let a := (↑(J⁻¹) : Mat K) *ᵥ x
  have hJa : J.val *ᵥ a = x := by unfold a;rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
  exact ⟨J,a,y,fun h => hx (by rw [← hJa,h,mulVec_zero]),hy,hJ,by rw [hJa];exact hR⟩

theorem anchor_or_line [IsAlgClosed K] (d : Alg21 K)
    (η : ProfileCol K) (hn : η ≠ 0) (hg : W72Generic d η) (u : Fin 21 → Kˣ)
    (c : (d.rescale u).NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) :
    Nonempty (PhysicalAtom d) ∨ finrank K (pencil (d.rescale u) η) = 1 := by
  let e := d.rescale u
  have ht' : profile e η = (2,4,1) := (profile_preserved d η u).trans ht
  by_cases h : 2 ≤ finrank K (pencil e η)
  · obtain ⟨J,a,y,ha,hy,hj,hr⟩ := pencil_members e η hn c hf ht' h
    obtain ⟨b,_⟩ := anchor_of_pencil d η hn hg u c hf ht J a y ha hy hj hr
    exact Or.inl ⟨b⟩
  right
  have hsec : finrank K (second e η) = 1 :=
    congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) ht'
  have hp : pencil e η ≠ ⊥ := by
    intro he
    apply hn
    apply pencil_kernel e η hn c hf hsec η
    intro M hM
    rw [he,Submodule.mem_bot] at hM
    rw [hM,zero_mulVec]
  have hh := Submodule.one_le_finrank_iff.mpr hp
  change finrank K (pencil e η) = 1
  omega

#print axioms pencil_members
#print axioms anchor_or_line
end R21.Pure
