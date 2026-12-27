import R21.D4Coordinates05
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)
def mixedRead05 (B : Vec K →ₗ[K] Vec K) (t : Vec K) : Mat K →ₗ[K] K where
  toFun m := t ⬝ᵥ B (t ᵥ* m)
  map_add' m n := by rw [vecMul_add,map_add,dotProduct_add]
  map_smul' c m := by simp [vecMul_smul,dotProduct_smul]

theorem mixedOuter05 (B : Vec K →ₗ[K] Vec K) (u v t : Vec K) :
    mixedRead05 B t (vecMulVec v u) = (t ⬝ᵥ B u) * (t ⬝ᵥ v) := by
  change t ⬝ᵥ B (t ᵥ* vecMulVec v u) = _
  rw [vecMul_vecMulVec,map_smul,dotProduct_smul,smul_eq_mul,mul_comm]

theorem mixed_representation05 (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (B : Vec K →ₗ[K] Vec K) (hg : ∀ a ∈ (p.projection e x y).range, a.2 = B a.1) :
    let P := p.left12 e x
    let Q := p.right12 e y
    let D := P ⊓ Q
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    let R := p.relations12 x y
    ∃ A C : (↥(p.darkᶜ) → K) →ₗ[K] Vec K,
      (∀ d ∈ D, A d = C d) ∧ (∀ w ∈ X, A w = 0) ∧
      (∀ w ∈ Q, C w = 0 ↔ w ∈ Y) ∧
      (∀ u ∈ P, ∀ v ∈ Q, ∀ w ∈ P, ∀ z ∈ Q, u*v-w*z ∈ R →
       ∀ t : Vec K, (t ⬝ᵥ A u)*(t ⬝ᵥ C v) = (t ⬝ᵥ A w)*(t ⬝ᵥ C z)) := by
  intro P Q D X Y R
  obtain ⟨A,C,hA,hC⟩ := p.coordinate_extensions05 e len allY x y hx hy hd hX hY
  refine ⟨B.comp A,C,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨a,ha,he⟩ := (show w ∈ P from hw.1)
    obtain ⟨b,hb,hf⟩ := (show w ∈ Q from hw.2)
    let q : p.spaceE e × p.spaceG e := (⟨a,ha⟩,⟨b,hb⟩)
    have hq : q ∈ p.matching e x y :=
      sub_eq_zero.mpr ((p.equal_visible05 x y hx hy hd hX hY _ _).mp (he.trans hf.symm))
    have h : p.parameterV e b = B (p.parameter e a) := hg _ ⟨⟨q,hq⟩,rfl⟩
    rw [LinearMap.comp_apply,← he,hA _ ha,he,← hf,hC _ hb,h]
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    rw [LinearMap.comp_apply,hA _ (Submodule.mem_sup_left ⟨u,rfl⟩),p.parameter_X,map_zero]
  · intro w hw
    constructor
    · intro he
      obtain ⟨b,hb,rfl⟩ := hw
      rw [hC _ hb] at he
      obtain ⟨v,hv⟩ := p.expandG e hb
      rw [he,show p.readV e.τ 0 = 0 from map_zero (p.readVLin e.τ),add_zero] at hv
      exact ⟨_,⟨v,hv.symm⟩,rfl⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      rw [hC _ (Submodule.mem_sup_left ⟨v,rfl⟩),p.parameter_Y]
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he t
    have hkill : p.image p.dark ≤ (mixedRead05 B t).ker := by
      rw [← p.full_alternating_space e len allY x y hx hy hd hX hY]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,j,hj,rfl⟩
      change mixedRead05 B t (vecMulVec j.2 i.1 - vecMulVec i.2 j.1) = 0
      rw [map_sub,mixedOuter05,mixedOuter05,hg i hi,hg j hj,mul_comm,sub_self]
    have hzero : p.synth (a*b-u*v) ∈ p.image p.dark := by
      rw [← p.quotient_test x y hx hy hd hX hY,map_sub,← p.normalize_product,← p.normalize_product]
      exact he
    have h := LinearMap.mem_ker.mp (hkill hzero)
    rw [map_sub,p.combine e ha hb,p.combine e hu hv,map_sub,mixedOuter05,mixedOuter05] at h
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hA _ ha,hA _ hu,hC _ hb,hC _ hv]
    exact sub_eq_zero.mp h

#print axioms mixed_representation05
end Kernel21.D0.Pair
