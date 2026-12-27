import R21.GDLift
import R21.GDPack

set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}

noncomputable def paired {W : Type*} [AddCommGroup W] [Module K W]
    (B C : W →ₗ[K] Mat K) : W →ₗ[K] Pairs K where
  toFun w := (B w).mulVecLin.prod (C w).mulVecLin
  map_add' := by intros;apply LinearMap.ext;intro t;simp [add_mulVec]
  map_smul' := by intros;apply LinearMap.ext;intro t;simp [smul_mulVec]

theorem paired_eq (A : Mat K) (U x r s : ProfileCol K)
    (h : ∀ t, A *ᵥ t = (r ⬝ᵥ t) • U + (s ⬝ᵥ t) • x) :
    A = vecMulVec U r + vecMulVec x s := by
  ext i j
  simpa [vecMulVec_apply,mul_comm] using congrFun (h (Pi.single j 1)) i

theorem packed_score (J : (Mat K)ˣ) (x u v : ProfileCol K)
    (B C : pairWords d η u v →ₗ[K] Mat K)
    (hb : ∀ w, d.toCoefficients.beta (B w) = input d η u * w.val)
    (hc : ∀ w, d.toCoefficients.beta (C w) = input d η v * w.val)
    (r : Triple (Rows η)) (w : pairWords d η u v)
    (h : packing η x (J.val *ᵥ u) (J.val *ᵥ v) r = paired B C w) :
    score d η x J u v r = 0 := by
  have hB : B w = vecMulVec (J.val *ᵥ u) r.1.val + vecMulVec x r.2.2.val := by
    apply paired_eq
    intro t
    exact congrArg Prod.fst (DFunLike.congr_fun h.symm t)
  have hC : C w = vecMulVec (J.val *ᵥ v) r.1.val + vecMulVec x r.2.1.val := by
    apply paired_eq
    intro t
    exact congrArg Prod.snd (DFunLike.congr_fun h.symm t)
  funext i
  have hm (A p q : ProfileCol K) (T : Mat K)
      (ht : T = vecMulVec A r.1.val + vecMulVec x p)
      (he : d.toCoefficients.beta T = input d η q * w.val) :
      (r.1.val ⬝ᵥ (d.V i *ᵥ A) + p ⬝ᵥ (d.V i *ᵥ x)) = (q ⬝ᵥ (d.U i *ᵥ η)) * w.val i := by
    have hh := congrFun he i
    change trace (d.V i * T) = d.toCoefficients.alpha (hyperplaneInput η q).val i * w.val i at hh
    rwa [ht,Matrix.mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,
      trace_vecMulVec,dotProduct_comm _ p,dotProduct_comm _ r.1.val,Coefficients.alpha_hyperplaneInput_apply] at hh
  simp only [score,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
  rw [hm _ _ _ _ hB (hb w),hm _ _ _ _ hC (hc w)]
  ring

theorem singleton_bound (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hya : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ) (hax : AxisForm d η J a y)
    (u v : ProfileCol K) (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0)
    (hi : LinearIndependent K ![u,v]) (ξ : Fin 21)
    (he : ∀ j, d.U j *ᵥ η ∈ K ∙ y → j = ξ) :
    3 ≤ finrank K (score d η (J.val *ᵥ a) J u v).ker := by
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
  let R := (LinearMap.proj ξ : (Fin 21 → K) →ₗ[K] K).domRestrict W
  obtain ⟨h0,h1,h2⟩ := cross_mem J a y u v hax hu hv
  refine large_kernel F G _ Y R (pack_inj η x _ _ hl) (packing_mem η x _ _ _ h0 h1 h2)
    ?_ ?_ h4 ?_ (packed_score J x u v B C (fun w => (hbc w).1) (fun w => (hbc w).2.1))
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
    have hje := he j (Submodule.mem_span_singleton.mpr ⟨s,hs.symm⟩)
    subst j
    exact hj hr
end R21.GD
