import R21.D333Intersection5
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def diagRead (B : Vec K ≃ₗ[K] Vec K) (t : Vec K) : Mat K →ₗ[K] K where
  toFun m := t ⬝ᵥ B.symm (m *ᵥ t)
  map_add' m n := by rw [add_mulVec,map_add,dotProduct_add]
  map_smul' c m := by simp [smul_mulVec,dotProduct_smul]

theorem diagOuter (B : Vec K ≃ₗ[K] Vec K) (u v t : Vec K) :
    diagRead B t (vecMulVec v u) = (t ⬝ᵥ u) * (t ⬝ᵥ B.symm v) := by
  change t ⬝ᵥ B.symm (vecMulVec v u *ᵥ t) = _
  simp [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm t u]

theorem diag_kills (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (B : Vec K ≃ₗ[K] Vec K) (hg : ∀ a ∈ (p.projection e x y).range, a.2 = B a.1)
    (t : Vec K) : p.image p.dark ≤ (diagRead B t).ker := by
  rw [← p.full_alternating_space e len allY x y hx hy hd hX hY]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change diagRead B t (vecMulVec b.2 a.1 - vecMulVec a.2 b.1) = 0
  rw [map_sub,diagOuter,diagOuter,hg a ha,hg b hb,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,mul_comm,sub_self]

theorem product_identity (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (B : Vec K ≃ₗ[K] Vec K) (hg : ∀ a ∈ (p.projection e x y).range, a.2 = B a.1)
    (u v w z : p.spaceE e)
    (he : p.normalizeWord (p.readU p.q x) u.val * p.normalizeWord (p.readU p.q x) v.val =
      p.normalizeWord (p.readU p.q x) w.val * p.normalizeWord (p.readU p.q x) z.val)
    (hsame : p.left12 e x = p.right12 e y) (t : Vec K) :
    (t ⬝ᵥ p.parameter e u.val) * (t ⬝ᵥ p.parameter e v.val) =
    (t ⬝ᵥ p.parameter e w.val) * (t ⬝ᵥ p.parameter e z.val) := by
  have hh (s : p.spaceE e) : ∃ b ∈ p.spaceG e,
      p.normalizeWord (p.readV p.r y) b = p.normalizeWord (p.readU p.q x) s.val ∧
      p.parameterV e b = B (p.parameter e s.val) := by
    have h : p.normalizeWord (p.readU p.q x) s.val ∈ p.left12 e x := ⟨_,s.property,rfl⟩
    rw [hsame] at h
    obtain ⟨b,hb,hb'⟩ := h
    let q : p.spaceE e × p.spaceG e := (s,⟨b,hb⟩)
    have hq : q ∈ p.matching e x y := sub_eq_zero.mpr
      ((p.equal_active_iff x y hx hy hd hX hY s.val b).mp hb'.symm)
    exact ⟨b,hb,hb',hg _ ⟨⟨q,hq⟩,rfl⟩⟩
  obtain ⟨b,hb,hb',hbB⟩ := hh v
  obtain ⟨c,hc,hc',hcB⟩ := hh z
  have hzero : p.synth (u.val*b - w.val*c) ∈ p.image p.dark := by
    rw [← p.quotient_test x y hx hy hd hX hY,map_sub,← p.normalize_product,← p.normalize_product,
      hb',hc',he,sub_self]
    exact Submodule.zero_mem _
  have heq := LinearMap.mem_ker.mp (p.diag_kills e len allY x y hx hy hd hX hY B hg t hzero)
  rw [map_sub,p.combine e u.property hb,p.combine e w.property hc,map_sub,diagOuter,diagOuter,
    hbB,hcB,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at heq
  exact sub_eq_zero.mp heq

#print axioms product_identity
end Kernel21.D0.Pair
