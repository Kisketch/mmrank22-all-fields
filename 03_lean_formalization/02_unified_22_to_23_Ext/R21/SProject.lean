import R21.SBound

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2.Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W}
  (f : Frame d)

theorem block_mem (i : d.J) (k : d.J → K) :
    block f.a i k ∈ supportedOn (f.g i) := by
  intro j hj
  change cut f.a ⊤ i k j = 0
  rw [stable_cut_apply,ite_eq_right hj]

theorem block_fix (i : d.J) (k : d.J → K) (hk : k ∈ supportedOn (f.g i)) :
    block f.a i k = k := by
  funext j
  change cut f.a ⊤ i k j = k j
  rw [stable_cut_apply]
  split
  · rfl
  · rename_i hn; exact (hk j hn).symm

theorem block_V (i j : d.J) (hj : j ∈ f.g i) : V j ∈ f.H i := by
  rw [← synth_single d.J V j]
  apply f.full
  intro k hk
  have hne : k ≠ j := fun h => hk (h.symm ▸ hj)
  simp [hne]

theorem rank_small (i : d.J) (hr : finrank K (f.H i) ≤ 1) :
    f.D i = ⊥ := by
  have hi := f.block_V i i ((mem_stableGroup _ _ _).mpr rfl)
  have hu : (K ∙ V i) ≤ f.H i := (Submodule.span_singleton_le_iff_mem _ _).mpr hi
  have hd : finrank K (K ∙ V i) = 1 := finrank_span_singleton (f.nzero i)
  have he := Submodule.eq_of_le_of_finrank_le hu (hr.trans_eq hd.symm)
  have hs : (f.g i).card ≤ 1 := by
    have hsub : f.g i ⊆ {i} := by
      intro j hj
      have hmem := f.block_V i j hj
      rw [← he] at hmem
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply Finset.mem_singleton.mpr
      by_contra hn
      exact f.nparallel j i hn ((mem_stableGroup _ _ _).mp hj) c hc.symm
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton i)
  have hh := (f.block_dims i).1
  rw [← he,hd] at hh
  exact Submodule.finrank_eq_zero.mp (by omega)

def Ordinary (i : d.J) : Prop :=
  ∀ k, B d k = 0 → block f.a i k ∈ f.N

theorem o_rank [Infinite K] (i : d.J) (ho : f.Ordinary i) : finrank K (f.H i) ≤ 2 :=
  ordinary_rank f.a (B d) i f.y f.base f.ext_read (fun k hk => (ho k hk).1)
    (outside_witness d.J V f.a i d.size (f.bounds i).1 (f.cap i))

theorem mul_block (i : d.J) (u y : Vec K) (k : d.J → K) :
    block f.a i (f.mult u y k) = f.mult u y (block f.a i k) := by
  funext j
  change cut f.a ⊤ i (f.mult u y k) j = _ * cut f.a ⊤ i k j
  rw [stable_cut_apply,stable_cut_apply]
  split
  · rfl
  · rw [mul_zero]

theorem ord_missing (i : d.J) (ho : f.Ordinary i) (hd : f.D i ≠ ⊥)
    (g : Vec K →ₗ[K] Mat K)
    (hg : ∀ k, ((B d).comp (block f.a i)) k = g (contract (f.a i) (B d k))) :
    ∃ k ∈ f.D i, B d (f.mult f.l f.y k) ∉ K ∙ g d.s := by
  by_contra! hn
  have hs : f.H i ≤ K ∙ g d.s := by
    rintro _ ⟨k,rfl⟩
    rw [hg]
    let v := contract (f.a i) (B d k)
    have he := f.p_read v 0 f.y
    rw [map_zero,add_zero] at he
    obtain ⟨z,hz⟩ := he
    change vecMulVec z d.s = vecMulVec f.y v - B d (f.mult f.l f.y (f.P v)) at hz
    have hw : block f.a i (f.P v) ∈ f.D i :=
      ⟨ho _ (f.map_mem d.p v f.xp).1, f.block_mem _ _⟩
    have hzero := hn _ hw
    have hq := hg (f.mult f.l f.y (f.P v))
    rw [LinearMap.comp_apply,f.mul_block] at hq
    rw [hq] at hzero
    have hh := congrArg (fun M => g (contract (f.a i) M)) hz
    simp only [contract_outer,map_sub,map_smul,f.base,one_smul] at hh
    change g v ∈ K ∙ g d.s
    rw [← eq_sub_iff_add_eq.mp hh]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hzero
  have hl := Submodule.finrank_mono hs
  apply hd
  apply f.rank_small i
  by_cases he : g d.s = 0
  · rw [he,Submodule.span_zero_singleton,finrank_bot] at hl;omega
  · rwa [finrank_span_singleton he] at hl

end R21.S2.Frame
