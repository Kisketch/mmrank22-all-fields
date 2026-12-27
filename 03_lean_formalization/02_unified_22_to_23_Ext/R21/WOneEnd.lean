import R21.WTwoShort
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η} {a b : K} {v w : Word K}

namespace OneCase
variable (p : OneCase f)

noncomputable def sliceLine (s : Col K) := p.rho.ker.map
  ((vecMulVecBilin K K).flip s : Col K →ₗ[K] Box K)

theorem dim_line {s : Col K} (hs : s ≠ 0) : finrank K (p.sliceLine s) = 2 := by
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero
    (show p.rho ≠ 0 from fun he => by have hh := p.eta;rw [he,LinearMap.zero_apply] at hh;exact zero_ne_one hh)
  let g := ((vecMulVecBilin K K).flip s : Col K →ₗ[K] Box K).domRestrict p.rho.ker
  have hi : Function.Injective g := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
    intro x y h
    apply Subtype.ext
    funext i
    exact mul_right_cancel₀ hj (congrArg (fun A : Box K => A i j) h)
  have hr : g.range = p.sliceLine s := LinearMap.range_domRestrict _ _
  have h3 : finrank K (Col K) = 3 := by simp [Col]
  rw [← hr,LinearMap.finrank_range_of_inj hi]
  exact Nat.add_right_cancel (show finrank K p.rho.ker + 1 = 2 + 1 from hdim.trans h3)

theorem line_eq [IsAlgClosed K] (hr : p.Root a v) (hn : v ≠ 0) (hs : (p.group a).ncard = 2) :
    p.sliceLine (f.row v) = vs d (p.group a) := by
  have hl : p.sliceLine (f.row v) ≤ vs d (p.group a) := by
    rintro _ ⟨y,hy,rfl⟩
    have he := p.image hr y
    rw [LinearMap.mem_ker.mp hy,zero_smul,sub_zero] at he
    exact he
  apply Submodule.eq_of_le_of_finrank_eq hl
  exact le_antisymm (Submodule.finrank_mono hl)
    ((spanCost _ _).trans (hs.trans (p.dim_line (p.row_nz hr hn)).symm).le)

theorem impossible [IsAlgClosed K] (p : OneCase f) : False := by
  obtain ⟨a,v,hr,hn,hs,hh⟩ := p.short_exists
  have h2 := p.many hr hn hs
  obtain ⟨_,h4,ht⟩ := p.count
  have ho : p.O.ncard = 4 := by omega
  obtain ⟨b,w,hab,hr',hn',hs'⟩ := hh ho
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (p.row_plane hr hn hs hr' hn' hs' hab ho)
  have hsub : vs d (p.group b) ≤ vs d (p.group a) := by
    rw [← p.line_eq hr hn hs,← p.line_eq hr' hn' hs',← hc]
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨c • y,p.rho.ker.smul_mem c hy,?_⟩
    change vecMulVec (c • y) (f.row v) = vecMulVec y (c • f.row v)
    ext i j
    simp [vecMulVec_apply,mul_left_comm,mul_assoc]
  let J := p.O ∪ (p.group a ∪ p.group b)
  have h8 : J.ncard = 8 := by
    unfold J
    rw [Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨p.disO a,p.disO b⟩),
      Set.ncard_union_eq (p.dis hab),hs,hs',ho]
  have he : vs d J ≤ vs d p.O ⊔ vs d (p.group a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rcases hi with h|h|h
    · exact Submodule.mem_sup_left (vs_mem d h)
    · exact Submodule.mem_sup_right (vs_mem d h)
    · exact Submodule.mem_sup_right (hsub (vs_mem d h))
  have hu : finrank K (vs d J) ≤ 4 := by
    have hu := Submodule.finrank_mono he
    have heq := Submodule.finrank_sup_add_finrank_inf_eq (vs d p.O) (vs d (p.group a))
    have ha := spanCost d (p.group a)
    omega
  have hh := p.bound.smallV J hu
  omega

end OneCase

theorem Frame.two [IsAlgClosed K] (f : Frame d η) (hb : Bounds d) : finrank K f.K₁ = 2 := by
  rcases f.pair_size with h|h
  · have hk : f.pair.ker ≠ ⊥ := by intro e;rw [f.dimK,e,finrank_bot] at h;omega
    obtain ⟨w,hw,hn⟩ := f.pair.ker.ne_bot_iff.mp hk
    have hn' : w.val ≠ 0 := fun e => hn (Subtype.ext e)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn'
    exact False.elim (OneCase.impossible (f := f) ⟨hb,h,w,hw,hn,j,hj⟩)
  · exact h

end R21.W
