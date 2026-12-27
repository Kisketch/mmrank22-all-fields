import R21.NNotKilled
set_option autoImplicit false
set_option maxHeartbeats 760000
open Matrix Module
open scoped Classical
namespace R21.Terminal
variable {K : Type*} [Field K]

variable {V W X Y Z : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

theorem tight_score_estimate (F : V →ₗ[K] Y) (G : W →ₗ[K] Y) (P : V →ₗ[K] Z)
    (H : Submodule K Y) {I : Type*} [Fintype I] (R : W →ₗ[K] (I → K))
    (hF : Function.Injective F) (hFH : F.range ≤ H) (hGH : G.range ≤ H)
    (hd : finrank K H ≤ finrank K V) (hw : 4 ≤ finrank K W)
    (hR : ∀ w, G w = 0 → R w = 0 → w = 0)
    (hP : ∀ v w, F v = G w → P v = 0) (hsmall : ∀ (h : 3 ≤ finrank K P.ker), finrank K P.ker = 3 ∧ ∃ z, P z = 0 ∧ z ∉ G.range.comap F) : finrank K W ≤ 2 + Fintype.card I := by
  have he := Submodule.eq_of_le_of_finrank_eq hFH
    (le_antisymm (Submodule.finrank_mono hFH) (by rw [LinearMap.finrank_range_of_inj hF];exact hd))
  have hm : G.range ≤ P.ker.map F := by
    rintro _ ⟨w,rfl⟩
    have hh := hGH (LinearMap.mem_range_self G w)
    rw [← he] at hh
    obtain ⟨v,hv⟩ := hh
    exact ⟨v,hP v w hv,hv⟩
  have hlo : finrank K G.range ≤ finrank K P.ker :=
    (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le F _)
  have h2 : finrank K G.range ≤ 2 := by
    by_contra! h
    obtain ⟨hdim,z,hz,hz'⟩ := hsmall (le_trans h hlo)
    have hm' : G.range < P.ker.map F :=
      lt_of_le_not_ge hm (fun h => hz' (h ⟨z,hz,rfl⟩))
    have hlt := (Submodule.finrank_lt_finrank_of_lt hm').trans_le (Submodule.finrank_map_le F _)
    omega
  have hinj : Function.Injective (R.domRestrict G.ker) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (hR _ x.property hx)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card] at hk
  have hh := G.finrank_range_add_finrank_ker
  omega

end R21.Terminal

open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD
theorem sharp_axis_count [IsAlgClosed K] (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ) (hax : AxisForm d η J a y)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (hi : LinearIndependent K ![u,v]) (hg : W72Generic d η) (j : Fin 21)
    (hj : d.U j *ᵥ η ∈ K ∙ y) (hvj : d.V j ≠ 0) :
    finrank K (pairWords d η u v) ≤ 2 + (axisSet d η y).ncard := by
  let x := J.val *ᵥ a
  let F := packing η x (J.val *ᵥ u) (J.val *ᵥ v)
  let H := admissible (envelope d η) u v
  let Y := admissibleMaps η H
  let W := pairWords d η u v
  have hy : y ≠ 0 := fun e => hya (by rw [e,zero_dotProduct])
  have ha : a ≠ 0 := fun e => hya (by rw [e,dotProduct_zero])
  have hia : LinearIndependent K ![u,a] := by
    rw [linearIndependent_fin2]
    refine ⟨ha,?_⟩
    intro c hc
    change c • a = u at hc
    rw [← hc,dotProduct_smul,smul_eq_mul] at hu
    rw [(mul_eq_zero.mp hu).resolve_right hya,zero_smul] at hc
    exact hi.ne_zero 0 hc.symm
  have hl : LinearIndependent K ![J.val *ᵥ u,x] := by
    rw [show ![J.val *ᵥ u,x] = J.val.mulVecLin ∘ ![u,a] by funext i;fin_cases i <;> rfl]
    exact hia.map' _ (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit))
  have h4 := cost_four hn core hf ht J a y h f ζ hya hp u v hu hv
  have hE : finrank K (envelope d η) = 4 :=
    (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans
      (congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) ht)
  have hH : finrank K H ≤ 3 := admissible_dim _ hE J (fun C hC => (hax C hC).1) y u v hy hu hv hi
  obtain ⟨t,ht'⟩ := exists_dotProduct_eq_one η hn
  have hdim : finrank K Y ≤ 6 := bound_maps η (dotProductBilin K K t) ht'
    (by simp [ProfileCol]) H hH Y (fun _ hw => hw)
  obtain ⟨B,C,hbc⟩ := pair_maps d η hn u v
  let G := paired B C
  let R : W →ₗ[K] (axisSet d η y → K) :=
    LinearMap.pi (fun j => (LinearMap.proj j.val : (Fin 21 → K) →ₗ[K] K).domRestrict W)
  obtain ⟨h0,h1,h2⟩ := cross_mem J a y u v hax hu hv
  rw [← Set.fintypeCard_eq_ncard]
  refine tight_score_estimate F G (score d η x J u v) Y R (pack_inj η x _ _ hl) (packing_mem η x _ _ _ h0 h1 h2)
    ?_ ?_ h4 ?_ (packed_score J x u v B C (fun w => (hbc w).1) (fun w => (hbc w).2.1)) ?_
  · rintro _ ⟨w,rfl⟩
    refine ⟨Prod.ext (hbc w).2.2.1 (hbc w).2.2.2.1,(hbc w).2.2.2.2⟩
  · have hd : finrank K (Rows η) = 2 := Nat.add_right_cancel (finrank_coordinateHyperplane_add_one η hn)
    rw [Module.finrank_prod,Module.finrank_prod,hd]
    exact hdim
  · intro w hw hr
    have hz (z : ProfileCol K) (T : Mat K) (ht : ∀ t, T *ᵥ t = 0)
        (hm : d.toCoefficients.beta T = input d η z * w.val) (j : Fin 21) (hj : w.val j ≠ 0) :
        z ⬝ᵥ (d.U j *ᵥ η) = 0 := by
      have hT : T = 0 := by ext k l;simpa using congrFun (ht (Pi.single l 1)) k
      have hh := congrFun hm j
      rw [hT,map_zero,Pi.zero_apply,Pi.mul_apply] at hh
      exact (d.toCoefficients.alpha_hyperplaneInput_apply η z j).symm.trans
        ((mul_eq_zero.mp hh.symm).resolve_right hj)
    apply Subtype.ext
    funext j
    by_contra hj
    have hzu := hz u (B w) (fun t => congrArg Prod.fst (DFunLike.congr_fun hw t)) (hbc w).1 j hj
    have hzv := hz v (C w) (fun t => congrArg Prod.snd (DFunLike.congr_fun hw t)) (hbc w).2.1 j hj
    obtain ⟨s,hs⟩ := two_q_annihilators_detect_line y u v (d.U j *ᵥ η) hy hu hv hi
      (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
    have hje : j ∈ axisSet d η y := Submodule.mem_span_singleton.mpr ⟨s,hs.symm⟩
    exact hj (congrFun hr ⟨j,hje⟩)

  · intro hker
    have hd : finrank K (Rows η) = 2 := Nat.add_right_cancel (finrank_coordinateHyperplane_add_one η hn)
    refine ⟨(rank_three _ hd (strict_score hn core hf x (by
      intro hz
      exact ha ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (hz.trans (mulVec_zero _).symm))) J u v hi) hker).1,?_⟩
    by_contra! hh
    apply not_all_killed hn hg core hf J a y h f ζ hya hp u v hu hv hi j hvj hker
    intro z hz
    obtain ⟨w,hw⟩ := (show F z ∈ G.range from hh z hz)
    have hB : B w = vecMulVec (J.val *ᵥ u) z.1.val + vecMulVec x z.2.2.val := by
      apply paired_eq
      intro t
      exact congrArg Prod.fst (DFunLike.congr_fun hw t)
    have hC : C w = vecMulVec (J.val *ᵥ v) z.1.val + vecMulVec x z.2.1.val := by
      apply paired_eq
      intro t
      exact congrArg Prod.snd (DFunLike.congr_fun hw t)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hj
    have kill (A p q : ProfileCol K) (T : Mat K)
        (hT : T = vecMulVec A z.1.val + vecMulVec x p)
        (he : d.toCoefficients.beta T = input d η q * w.val) (hyq : y ⬝ᵥ q = 0) :
        z.1.val ⬝ᵥ (d.V j *ᵥ A) + p ⬝ᵥ (d.V j *ᵥ x) = 0 := by
      have hh' := congrFun he j
      change trace (d.V j * T) = d.toCoefficients.alpha (hyperplaneInput η q).val j * w.val j at hh'
      rwa [hT,Matrix.mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
        dotProduct_comm _ p,dotProduct_comm _ z.1.val,Coefficients.alpha_hyperplaneInput_apply,← hs,
        dotProduct_smul,dotProduct_comm q,hyq,smul_zero,zero_mul] at hh'
    exact ⟨kill _ _ _ _ hB (hbc w).1 hu,kill _ _ _ _ hC (hbc w).2.1 hv⟩

#print axioms sharp_axis_count
end R21.Terminal
