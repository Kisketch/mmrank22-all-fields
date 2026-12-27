import R21.PDelta
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K]

theorem concentrated (M N B : Words K)
    (h1 : (1 : Fin 21 → K) ∈ M) (hM : finrank K M = 3)
    (hN : finrank K N = 9) (hD : finrank K (conductor N M) = 2)
    (hB : B ≤ coordinateOrthogonal (M*N)) (hb : finrank K B = 6)
    (hnz : ∀ a ∈ M, ∀ b ∈ B, a*b = 0 → a = 0 ∨ b = 0)
    (T : Finset (Fin 21))
    (hp : ∀ w ∈ coordinateOrthogonal (M*N), IsPointWord M w → ∀ i ∈ T, w i = 0)
    (hV : 8 ≤ finrank K (coordinateOrthogonal (M*N))) :
    ∃ L : Words K, L ≤ B ∧ 4 ≤ finrank K L ∧ ∀ w ∈ L, ∀ i ∈ T, w i = 0 := by
  let V := coordinateOrthogonal (M*N)
  have h := two_conductor_dimension_sum_bound M N V h1 hM le_rfl
  rw [hN,hD,Fintype.card_fin] at h
  have hu := Submodule.finrank_mono (conductor_le_of_one_mem V M h1)
  have hv := V.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hv
  change 8 ≤ finrank K V at hV
  have h8 : finrank K V = 8 := by omega
  have h7 : 7 ≤ finrank K (conductor V M) := by omega
  rcases one_bad_block M V h1 hM h8 h7 T hp with ⟨E,hE,he,hkill⟩|⟨G,a,ha,ha0,hG,hcut,hall⟩
  · refine ⟨B ⊓ E,inf_le_left,?_,fun w hw => hkill w hw.2⟩
    have hh := Submodule.finrank_sup_add_finrank_inf_eq B E
    have hm := Submodule.finrank_mono (show B ⊔ E ≤ V from sup_le hB hE)
    omega
  let f := (coordinateProjection K G).domRestrict B
  have hle : f.range ≤ V := by
    rintro _ ⟨w,rfl⟩
    exact hcut w.val (hB w.property)
  have hdis : B ⊓ f.range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨hz,⟨w,hw⟩⟩
    have hzero : a*z = 0 := by
      rw [← hw]
      funext j
      change a j * coordinateProjection K G w.val j = 0
      by_cases hj : j ∈ G
      · rw [hG j hj,zero_mul]
      · simp [hj]
    exact (hnz a ha z hz hzero).resolve_left ha0
  have hf := Submodule.finrank_sup_add_finrank_inf_eq B f.range
  rw [hdis,finrank_bot] at hf
  have hm := Submodule.finrank_mono (show B ⊔ f.range ≤ V from sup_le hB hle)
  refine ⟨f.ker.map B.subtype,?_,?_,?_⟩
  · rintro _ ⟨w,_,rfl⟩
    exact w.property
  · rw [Submodule.finrank_map_subtype_eq]
    have hh := f.finrank_range_add_finrank_ker
    omega
  · rintro _ ⟨w,hw,rfl⟩ i hi
    by_contra hn
    have hiG := hall w.val (hB w.property) i hi hn
    have hh : coordinateProjection K G w.val = 0 := hw
    exact hn (by simpa [hiG] using congrFun hh i)

theorem delta_le_one (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : MatrixDirectionGeneric d.U η) (c : d.NormalizedHyperplaneCore)
    (hf : c.F = coordinateHyperplane η)
    (hd : (profile d η).1 = 2)
    (hs : finrank K (sample (sliceSpace (highSpan d)) η).ker ≤ 3) :
    finrank K (coordinateOrthogonal
      (d.toCoefficients.alphaOn c.F * d.toCoefficients.gamma.range)) ≤ 7 := by
  by_contra! hV
  have hF : finrank K c.F = 2 := by
    have hh := c.codim_one
    rw [Fintype.card_fin] at hh
    omega
  obtain ⟨hM,hB,hN⟩ := d.restricted_dimensions c.F 1 (by decide) hF
  let M := d.toCoefficients.alphaOn c.F
  let N := d.toCoefficients.gamma.range
  let B := d.toCoefficients.betaInto c.F
  have hle : B ≤ coordinateOrthogonal (M*N) :=
    (le_coordinateOrthogonal_mul_iff M B N).mpr (d.restricted_product_le_orthogonal c.F)
  have hd' : finrank K (conductor N M) = 2 := by
    unfold M N
    rw [hf]
    exact hd
  obtain ⟨L,hL,h4,hkill⟩ := concentrated M N B c.one_mem hM hN hd' hle hB
    c.restricted_nz (high d) (no_high_point d η hn hg c hf) hV
  let S := sliceSpace (highSpan d)
  let f := sample S η
  have hinc : L ≤ f.ker.map (d.toCoefficients.beta.comp S.subtype) := by
    intro w hw
    obtain ⟨X,hX,rfl⟩ := hL hw
    have hx : X ∈ S := by
      apply (mem_sliceSpace _ _).mpr
      intro C hc
      induction hc using Submodule.span_induction with
      | mem C hc => obtain ⟨i,hi,rfl⟩ := hc;exact hkill _ hw i hi
      | zero => simp
      | add C D _ _ h1 h2 => rw [Matrix.add_mul,trace_add,h1,h2,add_zero]
      | smul a C _ h => rw [Matrix.smul_mul,trace_smul,h,smul_zero]
    refine ⟨⟨X,hx⟩,?_,rfl⟩
    change X *ᵥ η = 0
    funext j
    have hrow := (mem_matricesInto c.F X).mp hX (show X j ∈ X.vecMulLinear.range from
      ⟨Pi.single j 1,by simp; rfl⟩)
    rw [hf] at hrow
    change X j ⬝ᵥ η = 0
    rw [dotProduct_comm];exact hrow
  have hbad : 4 ≤ finrank K f.ker :=
    h4.trans ((Submodule.finrank_mono hinc).trans (Submodule.finrank_map_le _ _))
  exact (by decide : ¬4 ≤ 3) (hbad.trans hs)

#print axioms concentrated
#print axioms delta_le_one
end R21.Flat
