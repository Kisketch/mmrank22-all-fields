import R21.SAxes

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W}

theorem Config.inside_row (u y : Vec K) (C : Mat K)
    (w : Vec K) (hp : u ⬝ᵥ w = 0)
    (G : Set (Fin 21))
    (hG : ∀ i ∉ d.J, i ∉ G → ∃ v, vecMulVec w v = U i) :
    inside U V W d.J (vecMulVec y u) C ∈ Space V G := by
  apply Submodule.sum_mem
  intro i hi
  by_cases he : i ∈ G
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,he,rfl⟩)
  obtain ⟨v,hv⟩ := hG i (Finset.mem_compl.mp hi) he
  rw [← hv,trace_simple,vecMulVec_mulVec,op_smul_eq_smul,hp,zero_smul,dotProduct_zero,
    mul_zero,zero_smul]
  exact Submodule.zero_mem _

namespace Frame
variable (f : Frame d)

theorem p_read (u v y : Vec K) :
    vecMulVec y u - B d (f.mult f.l y (f.P u + f.Q v)) ∈ rowLine d.s := by
  let C := vecMulVec d.p u + vecMulVec d.q v
  have hL : f.l ᵥ* C = u := by
    unfold C
    rw [Matrix.vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,f.lp,f.lq,one_smul,zero_smul,add_zero]
  have he := f.action f.l y C
  rw [hL,← eq_sub_iff_add_eq' ] at he
  have hh : f.P u + f.Q v = f.read C := (map_add f.read _ _).symm
  rw [hh,← he,← d.p_space]
  exact Config.inside_row f.l y C d.q f.lq _ (fun i hi hn => d.pureQ i (((d.off _).mp hi).resolve_left hn))

theorem q_read (u v y : Vec K) :
    vecMulVec y v - B d (f.mult f.r y (f.P u + f.Q v)) ∈ Y d := by
  let C := vecMulVec d.p u + vecMulVec d.q v
  have hL : f.r ᵥ* C = v := by
    unfold C
    rw [Matrix.vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,f.rp,f.rq,one_smul,zero_smul,zero_add]
  have he := f.action f.r y C
  rw [hL,← eq_sub_iff_add_eq'] at he
  have hh : f.P u + f.Q v = f.read C := (map_add f.read _ _).symm
  rw [hh,← he]
  exact Config.inside_row f.r y C d.p f.rp _ (fun i hi hn => d.pureP i (((d.off _).mp hi).resolve_right hn))

theorem full (i : d.J) (c : d.J → K) (hc : c ∈ supportedOn (f.g i)) :
    B d c ∈ f.H i := by
  refine ⟨c,congrArg (B d) ?_⟩
  change cut f.a ⊤ i c = c
  funext j
  rw [stable_cut_apply]
  split
  · rfl
  · rename_i h; exact (hc j h).symm

theorem mul_mem (i : d.J) (u y : Vec K) (c : d.J → K)
    (hc : c ∈ supportedOn (f.g i)) : f.mult u y c ∈ supportedOn (f.g i) := by
  intro j hj
  change _ * c j = 0
  rw [hc j hj,mul_zero]

theorem p_local (i : d.J) (u v : Vec K) (hc : f.P u + f.Q v ∈ supportedOn (f.g i)) :
    u ∈ allowed (rowLine d.s ⊔ f.H i) := by
  intro y
  exact Submodule.mem_sup.mpr ⟨_,f.p_read u v y,_,f.full i _ (f.mul_mem i _ _ _ hc),sub_add_cancel _ _⟩

theorem q_local (i : d.J) (u v : Vec K) (hc : f.P u + f.Q v ∈ supportedOn (f.g i)) :
    v ∈ allowed (Y d ⊔ f.H i) := by
  intro y
  exact Submodule.mem_sup.mpr ⟨_,f.q_read u v y,_,f.full i _ (f.mul_mem i _ _ _ hc),sub_add_cancel _ _⟩

theorem zero_word (u v : Vec K) (hh : f.P u + f.Q v = 0) :
    u ∈ K ∙ d.s ∧ v ∈ K ∙ d.t := by
  have hu (y) := f.p_read u v y
  have hv (y) := f.q_read u v y
  constructor
  · rw [← allowed_one (rowLine d.s) le_rfl d.hs (by rw [row_dim d.hs];decide)]
    intro y
    simpa only [hh,map_zero,sub_zero] using hu y
  · rw [← allowed_one (Y d) d.q_space.1 d.ht (d.q_space.2.trans (by decide))]
    intro y
    simpa only [hh,map_zero,sub_zero] using hv y

theorem p_ker : f.P.ker = K ∙ d.s := by
  apply le_antisymm
  · intro u hu
    exact (f.zero_word u 0 (by rw [map_zero,add_zero];exact hu)).1
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr f.killP

theorem q_ker : f.Q.ker = K ∙ d.t := by
  apply le_antisymm
  · intro v hv
    exact (f.zero_word 0 v (by rw [map_zero,zero_add];exact hv)).2
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr f.killQ

theorem pq_dis : Disjoint f.P.range f.Q.range := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨u,rfl⟩ ⟨v,he⟩
  have hh := (f.zero_word u (-v) (by rw [map_neg,he,add_neg_cancel])).1
  rw [← f.p_ker] at hh
  exact hh

theorem dims : finrank K f.P.range = 2 ∧ finrank K f.Q.range = 2 ∧ finrank K f.L = 4 := by
  have hp := f.P.finrank_range_add_finrank_ker
  have hq := f.Q.finrank_range_add_finrank_ker
  rw [f.p_ker,finrank_span_singleton d.hs,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hp
  rw [f.q_ker,finrank_span_singleton d.ht,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hq
  have hd := Submodule.finrank_sup_add_finrank_inf_eq f.P.range f.Q.range
  rw [f.pq_dis.eq_bot,finrank_bot] at hd
  unfold L
  exact ⟨by omega,by omega,by omega⟩

end Frame
end R21.S2
