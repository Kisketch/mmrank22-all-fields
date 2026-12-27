import R21.D4Full05b
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def diagRead05 (B : Vec K ≃ₗ[K] Vec K) (t : Vec K) : Mat K →ₗ[K] K where
  toFun m := t ⬝ᵥ B.symm (m *ᵥ t)
  map_add' m n := by rw [add_mulVec,map_add,dotProduct_add]
  map_smul' c m := by simp [smul_mulVec,dotProduct_smul]

theorem diagOuter05 (B : Vec K ≃ₗ[K] Vec K) (u v t : Vec K) :
    diagRead05 B t (vecMulVec v u) = (t ⬝ᵥ u) * (t ⬝ᵥ B.symm v) := by
  change t ⬝ᵥ B.symm (vecMulVec v u *ᵥ t) = _
  simp [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm t u]

theorem diag_kills05 (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (B : Vec K ≃ₗ[K] Vec K) (hg : ∀ a ∈ (p.projection e x y).range, a.2 = B a.1)
    (t : Vec K) : p.image p.dark ≤ (diagRead05 B t).ker := by
  rw [← p.full_alternating_space e len allY x y hx hy hd hX hY]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change diagRead05 B t (vecMulVec b.2 a.1 - vecMulVec a.2 b.1) = 0
  rw [map_sub,diagOuter05,diagOuter05,hg a ha,hg b hb,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply,mul_comm,sub_self]

theorem graph_coordinate (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (B : Vec K ≃ₗ[K] Vec K) (hg : ∀ a ∈ (p.projection e x y).range, a.2 = B a.1) :
    let D := p.left12 e x ⊓ p.right12 e y
    let R := p.relations12 x y
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    ∃ A : D →ₗ[K] Vec K, (∀ w : D, A w = 0 → w.val ∈ X) ∧
      ∀ u v w z : D, u.val*v.val - w.val*z.val ∈ R → ∀ t : Vec K,
        (t ⬝ᵥ A u)*(t ⬝ᵥ A v) = (t ⬝ᵥ A w)*(t ⬝ᵥ A z) := by
  intro D R X
  let P := p.left12 e x
  let N := p.normalizeWord (p.readU p.q x)
  let g : p.spaceE e →ₗ[K] P :=
    (N.domRestrict (p.spaceE e)).codRestrict P (fun w => ⟨w.val,w.property,rfl⟩)
  have hsur : Function.Surjective g := by
    rintro ⟨w,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  obtain ⟨h,hh⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  let σ : D →ₗ[K] p.spaceE e := h.comp (Submodule.inclusion inf_le_left)
  let A := ((p.parameter e).comp (p.spaceE e).subtype).comp σ
  have hnorm (w : D) : N (σ w).val = w.val := by
    have h1 := congrArg (fun f : P →ₗ[K] P => (f ⟨w.val,w.property.1⟩).val) hh
    exact h1
  refine ⟨A,?_,?_⟩
  · intro w hw
    obtain ⟨u,hu⟩ := p.expandE e (σ w).property
    change p.parameter e (σ w).val = 0 at hw
    rw [hw,show p.readU e.t 0 = 0 from map_zero (p.readULin e.t),add_zero] at hu
    exact ⟨_,⟨u,hu.symm⟩,hnorm w⟩
  intro u v w z he t
  have hr (s : D) : ∃ b ∈ p.spaceG e,
      p.normalizeWord (p.readV p.r y) b = s.val ∧
      p.parameterV e b = B (A s) := by
    obtain ⟨b,hb,hb'⟩ := (show s.val ∈ p.right12 e y from s.property.2)
    let q : p.spaceE e × p.spaceG e := (σ s,⟨b,hb⟩)
    have hq : q ∈ p.matching e x y := sub_eq_zero.mpr
      ((p.equal_visible05 x y hx hy hd hX hY _ _).mp ((hnorm s).trans hb'.symm))
    exact ⟨b,hb,hb',hg _ ⟨⟨q,hq⟩,rfl⟩⟩
  obtain ⟨b,hb,hb',hbB⟩ := hr v
  obtain ⟨c,hc,hc',hcB⟩ := hr z
  have hzero : p.synth ((σ u).val*b - (σ w).val*c) ∈ p.image p.dark := by
    rw [← p.quotient_test x y hx hy hd hX hY,map_sub,← p.normalize_product,← p.normalize_product,
      hb',hc']
    change N (σ u).val*v.val - N (σ w).val*z.val ∈ R
    rwa [hnorm,hnorm]
  have heq := LinearMap.mem_ker.mp (p.diag_kills05 e len allY x y hx hy hd hX hY B hg t hzero)
  rw [map_sub,p.combine e (σ u).property hb,p.combine e (σ w).property hc,map_sub,diagOuter05,diagOuter05,
    hbB,hcB,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at heq
  exact sub_eq_zero.mp heq

#print axioms graph_coordinate
end Kernel21.D0.Pair
