import R21.GDAvoid
import R21.CYBase

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

open scoped Matrix

theorem common_input (X Y : ProfileCol K) (hy : Y ≠ 0)
    (S : Set (Fin 21)) (hcol : ∀ i ∈ S, d.U i *ᵥ η ∈ K ∙ X)
    (hV : ∀ i ∈ S, d.V i ∈ fixedColumnSpace (Q := Fin 3) Y)
    (hi : LinearIndependent K (d.toCoefficients.physicalContraction η))
    (z : ProfileCol K) (hz : z ≠ 0) (hk : ∀ i ∈ S, d.V i *ᵥ z = 0) : S.ncard ≤ 2 := by
  have hr (i : S) : ∃ r : ProfileCol K, vecMulVec Y r = d.V i.val := hV _ i.property
  choose r hr using hr
  choose a ha using (fun i : S => Submodule.mem_span_singleton.mp (hcol _ i.property))
  let L := coordinateHyperplane z
  have hmem (i : S) : a i • r i ∈ L := by
    have hh := hk _ i.property
    rw [← hr i,vecMulVec_mulVec,op_smul_eq_smul] at hh
    change z ⬝ᵥ (a i • r i) = 0
    rw [dotProduct_smul,dotProduct_comm,(smul_eq_zero.mp hh).resolve_right hy,smul_zero]
  let u := fun i : S => (⟨a i • r i,hmem i⟩ : L)
  let f : L →ₗ[K] (Mat K →ₗ[K] ProfileCol K) := {
    toFun v := {
      toFun T := (v.val ⬝ᵥ (T *ᵥ X)) • Y
      map_add' := by intros;rw [add_mulVec,dotProduct_add,add_smul]
      map_smul' := by intros;rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_smul];rfl }
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro T
      change ((v.val + w.val) ⬝ᵥ (T *ᵥ X)) • Y =
        (v.val ⬝ᵥ (T *ᵥ X)) • Y + (w.val ⬝ᵥ (T *ᵥ X)) • Y
      rw [add_dotProduct,add_smul]
    map_smul' := by
      intro r v
      apply LinearMap.ext
      intro T
      change ((r • v.val) ⬝ᵥ (T *ᵥ X)) • Y = r • ((v.val ⬝ᵥ (T *ᵥ X)) • Y)
      rw [smul_dotProduct,smul_eq_mul,mul_smul] }
  have hl : LinearIndependent K u := by
    apply LinearIndependent.of_comp f
    have he : f ∘ u = d.toCoefficients.physicalContraction η ∘ (Subtype.val : S → Fin 21) := by
      funext i
      apply LinearMap.ext
      intro T
      change ((a i • r i) ⬝ᵥ (T *ᵥ X)) • Y = d.V i.val *ᵥ (T *ᵥ (d.U i.val *ᵥ η))
      rw [← ha i,← hr i,vecMulVec_mulVec,op_smul_eq_smul,mulVec_smul,dotProduct_smul,smul_dotProduct]
    rw [he]
    exact hi.comp _ Subtype.val_injective
  have hd := finrank_coordinateHyperplane_add_one z hz
  rw [Fintype.card_fin] at hd
  rw [← Set.fintypeCard_eq_ncard]
  exact hl.fintype_card_le_finrank.trans (show finrank K L ≤ 2 from
    (show finrank K L = 2 from Nat.add_right_cancel hd).le)

theorem common_kernel (X Y : ProfileCol K) (S : Set (Fin 21))
    (hcol : ∀ i ∈ S, d.U i *ᵥ η ∈ K ∙ X)
    (hV : ∀ i ∈ S, d.V i ∈ fixedColumnSpace (Q := Fin 3) Y)
    (hn : η ≠ 0) (hne : ¬ ∃ q : K, Y = q • η)
    (hnz : ∀ i, d.U i *ᵥ η ≠ 0)
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K)
    (hay : y ⬝ᵥ a ≠ 0) (hp : PairEq d η J a y h f ζ)
    (A B : Module.End K (PlaneV y)) (hB : B ≠ 0)
    (ho : ∀ v, R21.Joint.OneRead d η J a h f v.val (A v).val (B v).val) :
    ∃ z : ProfileCol K, z ≠ 0 ∧ ∀ i ∈ S, d.V i *ᵥ z = 0 := by
  have hj (v : ProfileCol K) (hv : v ≠ 0) : J.val *ᵥ v ≠ 0 :=
    fun he => hv ((Matrix.mulVec_injective_iff_isUnit.mpr J.isUnit) (he.trans (mulVec_zero _).symm))
  have kill (g v : ProfileCol K) (hg : g ⬝ᵥ Y ≠ 0) (i : Fin 21) (hi : i ∈ S)
      (he : g ⬝ᵥ (d.V i *ᵥ v) = 0) : d.V i *ᵥ v = 0 := by
    obtain ⟨r,hr⟩ := hV i hi
    change vecMulVec Y r = d.V i at hr
    rw [← hr,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,smul_eq_mul] at he
    rw [← hr,vecMulVec_mulVec,op_smul_eq_smul,(mul_eq_zero.mp he).resolve_right hg,zero_smul]
  by_cases hh : h ⬝ᵥ Y = 0
  · have hf : f ⬝ᵥ Y ≠ 0 := fun h0 => hne (two_q_annihilators_detect_line η h f Y hn hp.1 hp.2.1
      hp.2.2.1 (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm]))
    have he (i) (hi : i ∈ S) (v) : h ⬝ᵥ (d.V i *ᵥ v) = 0 := by
      obtain ⟨r,hr⟩ := hV i hi
      change vecMulVec Y r = d.V i at hr
      rw [← hr,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,hh,smul_zero]
    by_cases halt : ∀ i ∈ S, d.V i *ᵥ (J.val *ᵥ a) = 0
    · exact ⟨_,hj a (fun e => hay (by rw [e,dotProduct_zero])),halt⟩
    push Not at halt
    obtain ⟨i,hi,hx⟩ := halt
    have hfx : f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ a)) ≠ 0 := fun e => hx (kill _ _ hf i hi e)
    have hi' := hp.2.2.2 i a
    rw [he i hi,zero_add] at hi'
    have hi0 := (hi' ▸ mul_ne_zero hay hfx : (a ⬝ᵥ (d.U i *ᵥ η)) * ζ i ≠ 0)
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hcol i hi)
    rw [← hk,dotProduct_smul,smul_eq_mul] at hi0
    have haX := right_ne_zero_of_mul (left_ne_zero_of_mul hi0)
    obtain ⟨v,hv⟩ : ∃ v, B v ≠ 0 := by
      by_contra! hall
      exact hB (LinearMap.ext hall)
    have hvi := hp.2.2.2 i v.val
    rw [he i hi,show y ⬝ᵥ v.val = 0 from v.property,zero_mul,zero_add,
      ← hk,dotProduct_smul,smul_eq_mul] at hvi
    have hvX := (mul_eq_zero.mp ((mul_eq_zero.mp hvi.symm).resolve_right (right_ne_zero_of_mul hi0))).resolve_left
      (left_ne_zero_of_mul (left_ne_zero_of_mul hi0))
    refine ⟨_,hj (B v).val (fun e => hv (Subtype.ext e)),?_⟩
    intro j hj'
    obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp (hcol j hj')
    have hmn : m ≠ 0 := fun h0 => hnz j (by rw [← hm,h0,zero_smul])
    have h0 := ho v j
    rw [he j hj',zero_add,← hm,dotProduct_smul,dotProduct_smul,hvX,smul_zero,zero_mul,add_zero,
      smul_eq_mul] at h0
    exact kill _ _ hf j hj' ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hmn haX))
  obtain ⟨v,hv,hX,hy⟩ := GD.separate_two X y
  refine ⟨_,hj v hv,?_⟩
  intro i hi
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (hcol i hi)
  have he := hp.2.2.2 i v
  rw [dotProduct_comm y,hy,zero_mul,add_zero,← hk,dotProduct_smul,hX,smul_zero,zero_mul] at he
  exact kill _ _ hh i hi he

theorem no_three_common [IsAlgClosed K] {a d : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (hd : d ∈ orbit a)
    (X Y : ProfileCol K) (hx : X ≠ 0) (hy : Y ≠ 0) (S : Set (Fin 21))
    (hU : ∀ i ∈ S, d.U i ∈ fixedColumnSpace (Q := Fin 3) Y)
    (hW : ∀ i ∈ S, d.W i ∈ fixedColumnSpace (Q := Fin 3) X) : S.ncard ≤ 2 := by
  have hP : R21.Joint.Dense (OpenAt p) := by
    intro q hq
    obtain ⟨t,ht⟩ : ∃ t, MvPolynomial.eval t (q*p) ≠ 0 := by
      by_contra! hh
      exact mul_ne_zero hq hr.1 (MvPolynomial.funext (by simpa [OpenAt] using hh))
    rw [map_mul] at ht
    exact ⟨t,left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩
  obtain ⟨t,_,hp,hn⟩ := GD.avoid_along hP _ hy 1 one_ne_zero
  have ht := (hr.2.1 t hp).1
  obtain ⟨u,core,J,b,y,h,f,c,z,A,B,hF,_,_,_,hay,_,hpair,hB,hobs,_,_,_,_,_,hli,_⟩ :=
    ((ho.1.1.1.1.1 t hp).2 _ (cycle_mem (cycle_mem hd))).1
  let D := d.rotate.rotate.rescale u
  have hcol (i : Fin 21) (hi : i ∈ S) : D.U i *ᵥ t ∈ K ∙ X := by
    obtain ⟨r,he⟩ := hW i hi
    change vecMulVec X r = d.W i at he
    change ((↑((u i)⁻¹) : K) • d.W i) *ᵥ t ∈ _
    rw [← he,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self X))
  have h1 := core.one_mem
  rw [hF] at h1
  obtain ⟨l,hl⟩ := D.exists_normalizing_row t ht h1
  have hnz (i) : D.U i *ᵥ t ≠ 0 := fun h0 => zero_ne_one (by
    have hh := hl i;rw [h0,dotProduct_zero] at hh;exact hh)
  obtain ⟨v,hv,hkill⟩ := common_kernel X Y S hcol hU ht hn hnz J b y h f z.val hay hpair A B hB hobs
  exact common_input X Y hy S hcol hU hli v hv hkill

#print axioms no_three_common
end R21.CY

