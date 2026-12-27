import R21.WShortCount
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η} {a b : K} {v w : Word K}

theorem pair_null (s t : Col K) : ∃ y : Col K, y ≠ 0 ∧ s ⬝ᵥ y = 0 ∧ t ⬝ᵥ y = 0 := by
  let L := (dotProductBilin K K s).prod (dotProductBilin K K t)
  have hh := L.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le L.range
  rw [Module.finrank_prod,Module.finrank_self] at hl
  simp only [Module.finrank_pi,Fintype.card_fin] at hh
  have hk : L.ker ≠ ⊥ := by intro h;rw [h,finrank_bot] at hh;omega
  obtain ⟨y,hy,hn⟩ := L.ker.ne_bot_iff.mp hk
  exact ⟨y,hn,congrArg Prod.fst (LinearMap.mem_ker.mp hy),congrArg Prod.snd (LinearMap.mem_ker.mp hy)⟩

theorem vs_mem (d : Full K) {I : Set (Fin 21)} {j} (hj : j ∈ I) : d.V j ∈ vs d I :=
  Submodule.subset_span ⟨j,hj,rfl⟩

theorem band_kill {s y : Col K} (h : s ⬝ᵥ y = 0) {V : Box K} (hv : V ∈ band s) :
    V *ᵥ y = 0 := by
  obtain ⟨x,hx⟩ := hv
  change vecMulVec x s = V at hx
  rw [← hx,vecMulVec_mulVec,h]
  simp

namespace OneCase
variable (p : OneCase f)

theorem disO (a : K) : Disjoint p.O (p.group a) :=
  Set.disjoint_left.mpr (fun _ hi hj => hj.1.2 hi)

theorem many [IsAlgClosed K] (hr : p.Root a v) (hn : v ≠ 0) (hs : (p.group a).ncard = 2) :
    2 ≤ finrank K (vs d p.O) := by
  obtain ⟨hz,hmem,hle⟩ := p.short hr hn hs
  by_contra! h
  have hl : K ∙ p.fixup v ≤ vs d p.O := by
    rw [Submodule.span_singleton_le_iff_mem];exact p.fix_mem v
  have he := Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl)
    (by rw [finrank_span_singleton hz];omega))
  have hv : vs d p.O ≤ band (f.row v) := by
    rw [← he,Submodule.span_singleton_le_iff_mem];exact hmem
  have hb := p.bound.rowV _ (p.row_nz hr hn) (p.O ∪ p.group a) (by
    intro j hj
    rcases hj with ho|hg
    · exact hv (vs_mem d ho)
    · exact hle (vs_mem d hg))
  rw [Set.ncard_union_eq (p.disO a),hs] at hb
  have := p.count.1
  omega

theorem row_plane [IsAlgClosed K] (hr : p.Root a v) (hn : v ≠ 0) (hs : (p.group a).ncard = 2)
    (hr' : p.Root b w) (hn' : w ≠ 0) (hs' : (p.group b).ncard = 2) (hab : a ≠ b)
    (ho : p.O.ncard = 4) : f.row w ∈ K ∙ f.row v := by
  by_contra ht
  obtain ⟨hz,hmem,hle⟩ := p.short hr hn hs
  obtain ⟨hz',hmem',hle'⟩ := p.short hr' hn' hs'
  have hi : LinearIndependent K ![p.fixup w,p.fixup v] := by
    rw [linearIndependent_fin2]
    refine ⟨hz,?_⟩
    intro c hc
    have hm : p.fixup w ∈ band (f.row v) := by rw [← show c • p.fixup v = p.fixup w from hc];exact Submodule.smul_mem _ c hmem
    exact hz' (Submodule.disjoint_def.mp (band_disjoint ht) _ hm hmem')
  let D := Submodule.span K (Set.range ![p.fixup w,p.fixup v])
  have hsub : D ≤ vs d p.O := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact p.fix_mem w
    · exact p.fix_mem v
  have hu := p.count.2.2
  have he := Submodule.eq_of_le_of_finrank_eq hsub
    (le_antisymm (Submodule.finrank_mono hsub) (by unfold D;rw [finrank_span_eq_card hi,Fintype.card_fin];omega))
  obtain ⟨y,hy,he1,he2⟩ := pair_null (f.row v) (f.row w)
  have hdo : vs d p.O ≤ ((Matrix.mulVecBilin K K).flip y).ker := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact band_kill he2 hmem'
    · exact band_kill he1 hmem
  have hcard := p.bound.planeV y hy (p.O ∪ (p.group a ∪ p.group b)) (by
    intro j hj
    rcases hj with h|h|h
    · exact hdo (vs_mem d h)
    · exact band_kill he1 (hle (vs_mem d h))
    · exact band_kill he2 (hle' (vs_mem d h)))
  rw [Set.ncard_union_eq (Set.disjoint_union_right.mpr ⟨p.disO a,p.disO b⟩),
    Set.ncard_union_eq (p.dis hab),hs,hs',ho] at hcard
  omega
end OneCase
end R21.W
