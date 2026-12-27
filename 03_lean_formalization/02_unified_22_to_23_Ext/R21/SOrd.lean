import R21.SProject

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2.Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W} (f : Frame d)

theorem q_clean (k : d.J → K) (hk : k ∈ f.Q.range) (y : Vec K) :
    B d (f.mult f.l y k) ∈ rowLine d.s := by
  obtain ⟨v,rfl⟩ := hk
  have he := f.p_read 0 v y
  rw [map_zero,zero_add,vecMulVec_zero,zero_sub] at he
  exact (Submodule.neg_mem_iff _).mp he

theorem ord_gap [Infinite K] (i : d.J) (ho : f.Ordinary i) (hd : f.D i ≠ ⊥) :
    ∃ k ∈ f.D i, k ∉ f.L ∧
      ∀ w ∈ f.Q.range, ∀ v ∈ f.Z i, ∀ c : K, k ≠ v + c • block f.a i w := by
  obtain ⟨g,hg⟩ := factor_ordinary f.a (B d) i f.y f.base f.ext_read ((B d).comp (block f.a i))
    (fun k hk => (ho k hk).1) (fun k => congrArg (B d) (block_self f.a i k))
  obtain ⟨k,hk,hn⟩ := f.ord_missing i ho hd g hg
  have ht (w : d.J → K) (hw : w ∈ f.Q.range) :
      B d (f.mult f.l f.y (block f.a i w)) ∈ K ∙ g d.s := by
    have hh := hg (f.mult f.l f.y w)
    rw [LinearMap.comp_apply,f.mul_block] at hh
    rw [hh]
    obtain ⟨z,hz⟩ := f.q_clean w hw f.y
    change vecMulVec z d.s = _ at hz
    rw [← hz,contract_outer,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hv (v : d.J → K) (h : v ∈ f.Z i) : B d (f.mult f.l f.y v) ∈ K ∙ g d.s := by
    have hw := ht v (f.small_group i (f.o_rank i ho) h)
    rwa [f.block_fix i v h.2] at hw
  refine ⟨k,hk,fun hm => hn (hv k ⟨hm,hk.2⟩),?_⟩
  intro w hw v h c he
  apply hn
  rw [he,map_add,map_smul,map_add,map_smul]
  exact Submodule.add_mem _ (hv _ h) (Submodule.smul_mem _ _ (ht _ hw))

theorem ord_project [Infinite K] (i : d.J) (ho : f.Ordinary i) (w : d.J → K) (hw : w ∈ f.Q.range) :
    block f.a i w ∈ f.Z i := by
  have hm : block f.a i w ∈ f.D i :=
    ⟨ho w (f.subN (show w ∈ f.L from Submodule.mem_sup_right hw)).1,f.block_mem _ _⟩
  by_cases hl : block f.a i w ∈ f.L
  · exact ⟨hl,hm.2⟩
  have hd : f.D i ≠ ⊥ := by
    intro he
    rw [he] at hm
    have hh : block f.a i w = 0 := hm
    exact hl (by rw [hh];exact f.L.zero_mem)
  obtain ⟨k,hk,_,hne⟩ := f.ord_gap i ho hd
  have he := (f.block_dims i).2.2
  have hu := f.N_dim
  have hsub : f.Z i ≤ f.D i := inf_le_inf_right _ f.subN
  obtain ⟨v,c,hv,h⟩ := one_more _ _ hsub (by omega) _ hm (fun h => hl h.1) k hk
  exact (hne w hw v hv c h).elim

theorem no_full_split [Infinite K] (ho : ∀ i, f.Ordinary i) : False := by
  obtain ⟨E,hE,hf⟩ := f.weak_line
  have hs : f.Q.range ≤ E := by
    intro k hk
    apply assemble f.a ⊤
    intro i
    exact hf i (f.o_rank i (ho i)) (f.ord_project i (ho i) k hk)
  have hu := Submodule.finrank_mono hs
  rw [f.dims.2.1] at hu
  omega

theorem ord_zero [Infinite K] (i : d.J) (ho : f.Ordinary i) (he : f.L = f.N) : f.D i = ⊥ := by
  by_contra hn
  obtain ⟨k,hk,hne,_⟩ := f.ord_gap i ho hn
  exact hne (he.symm ▸ hk.1)

end R21.S2.Frame
