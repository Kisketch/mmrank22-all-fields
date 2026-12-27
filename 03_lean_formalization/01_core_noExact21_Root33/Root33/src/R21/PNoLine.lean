import R21.PTheta
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure
open scoped Classical
namespace R21.Flat
variable {K : Type*} [Field K] {d : Alg21 K} {η r : ProfileCol K}
  {w : Fin 21 → K} {J : (Mat K)ˣ}

theorem LineData.transfer (h : LineData d η r w J) (t u f : ProfileCol K)
    (ht : r ⬝ᵥ t = 0) (hi : LinearIndependent K ![t,η])
    (hft : f ⬝ᵥ t = 1) (hfη : f ⬝ᵥ η = 0)
    (B : Mat K) (hb : d.toCoefficients.beta B = d.toCoefficients.alpha (vecMulVec t u) * w)
    (hbt : B *ᵥ t = 0) (hbη : B *ᵥ η = 0) :
    u ∈ d.rotate.toCoefficients.supportedTestImage {i | w i = 0} := by
  let G := {i | w i = 0}
  have hr (i : Fin 3) : ∃ c : K, B i = c • r :=
    two_q_annihilators_detect_line r t η (B i) h.1 ht h.2.1 hi
      (congrFun hbt i) (congrFun hbη i)
  choose x hx using hr
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr J.isUnit x
  have hB : B = vecMulVec (J.val *ᵥ v) r := by
    rw [hv]
    ext i j
    exact congrFun (hx i) j
  let A := vecMulVec t u - vecMulVec η v
  have hz : d.toCoefficients.alpha A * w = 0 := by
    unfold A
    rw [map_sub,sub_mul,← hb,← h.2.2 v,hB,sub_self]
  have hA : A ∈ d.rotate.toCoefficients.supportedTests G := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi'
    exact (mul_eq_zero.mp (show d.toCoefficients.alpha A i * w i = 0 from congrFun hz i)).resolve_right hi'
  apply le_iSup (fun C : d.rotate.toCoefficients.supportedTests G => C.val.vecMulLinear.range) ⟨A,hA⟩
  refine ⟨f,?_⟩
  change f ᵥ* A = u
  rw [show A = vecMulVec t u - vecMulVec η v from rfl,vecMul_sub,vecMul_vecMulVec,
    vecMul_vecMulVec,hft,hfη,one_smul,zero_smul,sub_zero]

theorem LineData.impossible (h : LineData d η r w J)
    (hn : η ≠ 0) (hg : W72Generic d η) (hd : finrank K (perp d η) ≤ 7) : False := by
  have hh := finrank_coordinateHyperplane_add_one r h.1
  rw [Fintype.card_fin] at hh
  have h2 : finrank K (coordinateHyperplane r) = 2 := Nat.add_right_cancel hh
  have hl : Submodule.span K {η} < coordinateHyperplane r :=
    lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).mpr h.2.1)
      (by intro he;rw [← he,finrank_span_singleton hn] at h2;omega)
  obtain ⟨t,ht,hnot⟩ := IsConcreteLE.exists_of_lt hl
  have hi : LinearIndependent K ![t,η] := by
    rw [linearIndependent_fin2]
    exact ⟨hn,fun k hk => hnot (Submodule.mem_span_singleton.mpr ⟨k,hk⟩)⟩
  obtain ⟨f,_,hft,hfη,_,_⟩ := two_independent_dual_rows t η hi
  obtain ⟨u,v,B,C,hli,hbη,hcη,hb,hc⟩ := h.two_read hn hd t ht
  obtain ⟨hbt,hct⟩ := exchange d w t u v B C hli hb hc
  let G := {i | w i = 0}
  let S := d.rotate.toCoefficients.supportedTestImage G
  have hu : u ∈ S := h.transfer t u f ht hi hft hfη B hb hbt hbη
  have hv : v ∈ S := h.transfer t v f ht hi hft hfη C hc hct hcη
  have hle : Submodule.span K (Set.range ![u,v]) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j <;> assumption
  have hmin := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli,Fintype.card_fin] at hmin
  have hmax := (d.rotate.supportedTestImage_mass G).trans
    (d.rotate.rotate.finrank_span_coefficients_le_ncard G)
  have hupp := hmax.trans (h.few hg)
  change 3 * finrank K S ≤ 4 at hupp
  exact (by decide : ¬ 3 * 2 ≤ 4) ((Nat.mul_le_mul_left 3 hmin).trans hupp)

theorem no_line (d : Alg21 K) (η : ProfileCol K) (hn : η ≠ 0)
    (hg : W72Generic d η) (hdir : MatrixDirectionGeneric d.U η)
    (c : d.NormalizedHyperplaneCore) (hf : c.F = coordinateHyperplane η)
    (hp : profile d η = (2,4,1))
    (hs : finrank K (sample (sliceSpace (highSpan d)) η).ker ≤ 3) :
    finrank K (pencil d η) ≠ 1 := by
  have hd : (profile d η).1 = 2 := by rw [hp]
  have hz : finrank K (second d η) = 1 :=
    congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) hp
  have hdel := delta_le_one d η hn hdir c hf hd hs
  rw [hf] at hdel
  intro hline
  obtain ⟨r,w,J,h⟩ := from_line d η hn c hf hz hline
  exact h.impossible hn hg hdel

#print axioms LineData.impossible
#print axioms no_line
end R21.Flat
