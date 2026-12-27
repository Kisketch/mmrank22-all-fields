import R21.NRelation
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

namespace Fiber
variable (C : Fiber d η)

theorem some_col : ∃ i : C.I, C.col i ∉ K ∙ η := by
  by_contra! hh
  have hi : LinearIndependent K C.extra := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    have he (r : ProfileCol K) (hr : η ⬝ᵥ r = 0) (j : C.I) : r ⬝ᵥ C.col j = 0 := by
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hh j)
      rw [← ha,dotProduct_smul,dotProduct_comm,hr,smul_zero]
    apply Fintype.linearIndependent_iff.mp C.triple_ind z _ i
    funext k
    simp only [smul_eq_mul] at hz
    fin_cases k <;> simp [Finset.sum_apply,image3,he C.h C.hp.1,he C.f C.hp.2.1,hz,-mulVec_mulVec]
  have hl := hi.fintype_card_le_finrank
  have h2 : 2 ≤ Fintype.card C.I := by rw [Set.fintypeCard_eq_ncard];exact C.size
  rw [Module.finrank_self] at hl
  omega

noncomputable def principal : Triple (Rows η) := (⟨C.h,C.hp.1⟩,0,0)
noncomputable abbrev scoreMap := score d η C.x C.J C.u C.v

theorem principal_zero : C.scoreMap C.principal = 0 := by
  funext i
  have h1 := C.hp.2.2.2 i C.u
  have h2 := C.hp.2.2.2 i C.v
  rw [C.hu,zero_mul,add_zero] at h1
  rw [C.hv,zero_mul,add_zero] at h2
  simp only [scoreMap,score,principal,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_zero,zero_dotProduct,
    add_zero,h1,h2,Pi.zero_apply]
  ring

theorem principal_only (hd : ¬ LinearIndependent K C.image2)
    (z : Triple (Rows η)) (h0 : C.scoreMap z = 0)
    (hz : ∀ i ∈ axisSet d η C.y, KilledAt d η C.J C.a C.u C.v i z) :
    z ∈ K ∙ C.principal := by
  obtain ⟨l,hl⟩ := C.first_along hd z hz
  let w := z - l • C.principal
  have hw : w ∈ C.scoreMap.ker := by
    rw [LinearMap.mem_ker];unfold w;rw [map_sub,map_smul,h0,C.principal_zero,smul_zero,sub_zero]
  let W : C.scoreMap.ker := ⟨w,hw⟩
  have hW : W ∈ (bottom C.scoreMap).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change z.1.val - l • C.h = 0
    exact sub_eq_zero.mpr hl
  let t : (bottom C.scoreMap).ker := ⟨W,hW⟩
  suffices ht : t = 0 by
    have hh : w = 0 := congrArg (fun x : (bottom C.scoreMap).ker => x.val.val) ht
    exact Submodule.mem_span_singleton.mpr ⟨l,(sub_eq_zero.mp hh).symm⟩
  by_contra ht
  have hx : C.x ≠ 0 := by
    intro h
    have ha := (Matrix.mulVec_injective_iff_isUnit.mpr C.J.isUnit) (h.trans (mulVec_zero _).symm)
    exact C.ha (by rw [ha,dotProduct_zero])
  have hli := strict_score C.hn C.core C.hf C.x hx C.J C.u C.v C.hi t ht
  have hpair : LinearIndependent K ![z.2.1.val,z.2.2.val] := by
    have h' := hli.map' (coordinateHyperplane η).subtype
      (LinearMap.ker_eq_bot.mpr (coordinateHyperplane η).subtype_injective)
    rw [show (coordinateHyperplane η).subtype ∘ ![projD C.scoreMap t,projR C.scoreMap t] =
      ![z.2.1.val,z.2.2.val] by
        funext j
        fin_cases j
        · change z.2.1.val - l • (0 : ProfileCol K) = z.2.1.val
          rw [smul_zero,sub_zero]
        change z.2.2.val - l • (0 : ProfileCol K) = z.2.2.val
        rw [smul_zero,sub_zero]] at h'
    exact h'
  obtain ⟨i,hi⟩ := C.some_col
  obtain ⟨h1,h2⟩ := hz i.val i.property
  rw [hl,smul_dotProduct,C.kills i _ C.hu,smul_zero,zero_add] at h1
  rw [hl,smul_dotProduct,C.kills i _ C.hv,smul_zero,zero_add] at h2
  obtain ⟨r,hr⟩ := two_q_annihilators_detect_line η z.2.1.val z.2.2.val (C.col i)
    C.hn z.2.1.property z.2.2.property hpair (by rw [dotProduct_comm];exact h2)
      (by rw [dotProduct_comm];exact h1)
  exact hi (Submodule.mem_span_singleton.mpr ⟨r,hr.symm⟩)

#print axioms some_col
#print axioms principal_only
end Fiber
end R21.Terminal
