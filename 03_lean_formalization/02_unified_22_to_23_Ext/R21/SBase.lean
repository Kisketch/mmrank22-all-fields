import R21.OrdinaryLower
import R21.Tests
import MMRank.PhysicalConductor
import R21.PhysicalLift

set_option autoImplicit false
open Matrix Module R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2
variable {K : Type u} [Field K]

def supp (W : Terms K) (p s : Vec K) : Set (Fin 21) :=
  {i | trace (W i * vecMulVec p s) ≠ 0}

structure Config (U V W : Terms K) where
  h : Exact21 U V W
  p : Vec K
  q : Vec K
  s : Vec K
  t : Vec K
  hp : p ≠ 0
  hq : q ≠ 0
  hs : s ≠ 0
  ht : t ≠ 0
  ind : ∀ k : K, q ≠ k • p
  dis : Disjoint (supp W p s) (supp W q t)
  three : (supp W p s).ncard = 3
  four : (supp W q t).ncard = 4
  pureP : ∀ i ∈ supp W p s, ∃ v, vecMulVec p v = U i
  pureQ : ∀ i ∈ supp W q t, ∃ v, vecMulVec q v = U i

variable {U V W : Terms K}

noncomputable def Config.J (d : Config U V W) : Finset (Fin 21) :=
  (supp W d.p d.s ∪ supp W d.q d.t).toFinsetᶜ

theorem Config.off (d : Config U V W) (i : Fin 21) :
    i ∉ d.J ↔ i ∈ supp W d.p d.s ∨ i ∈ supp W d.q d.t := by
  simp [Config.J]
  tauto

theorem Config.size (d : Config U V W) : d.J.card = 14 := by
  rw [Config.J,Finset.card_compl,Fintype.card_fin,← Set.ncard_eq_toFinset_card',
    Set.ncard_union_eq d.dis (Set.toFinite _) (Set.toFinite _),d.three,d.four]

theorem Config.testP (d : Config U V W) (i : d.J) :
    trace (W i * vecMulVec d.p d.s) = 0 := by
  by_contra he
  exact ((d.off i).mpr (Or.inl he)) i.property

theorem Config.testQ (d : Config U V W) (i : d.J) :
    trace (W i * vecMulVec d.q d.t) = 0 := by
  by_contra he
  exact ((d.off i).mpr (Or.inr he)) i.property

def Space (V : Terms K) (G : Set (Fin 21)) := Submodule.span K (V '' G)

theorem space_dim (V : Terms K) (G : Set (Fin 21)) : finrank K (Space V G) ≤ G.ncard := by
  have he : V '' G = Set.range fun i : G => V i := by
    ext M
    constructor
    · rintro ⟨j,hj,rfl⟩;exact ⟨⟨j,hj⟩,rfl⟩
    · rintro ⟨j,rfl⟩;exact ⟨j,j.property,rfl⟩
  rw [Space,he,← Set.fintypeCard_eq_ncard]
  exact finrank_range_le_card (R := K) (fun i : G => V i)

noncomputable def rowLine (s : Vec K) : Submodule K (Mat K) :=
  ((vecMulVecBilin K K).flip s : Vec K →ₗ[K] Mat K).range

theorem row_dim {s : Vec K} (hs : s ≠ 0) : finrank K (rowLine s) = 3 := by
  have he : Function.Injective ((vecMulVecBilin K K).flip s : Vec K →ₗ[K] Mat K) := by
    intro a b h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hs
    funext i
    exact mul_right_cancel₀ hj (congrArg (fun M : Mat K => M i j) h)
  rw [rowLine, LinearMap.finrank_range_of_inj he,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem row_le (h : Exact21 U V W) (p s : Vec K) (hp : p ≠ 0) :
    rowLine s ≤ Space V (supp W p s) := by
  obtain ⟨z,hz⟩ := MMRank.exists_dotProduct_eq_one p hp
  rintro _ ⟨y,rfl⟩
  change vecMulVec y s ∈ _
  have he := h.cyclic.cyclic (vecMulVec p s) (vecMulVec y z)
  rw [Matrix.vecMulVec_mul,Matrix.vecMul_vecMulVec,hz,one_smul] at he
  rw [he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : trace (W i * vecMulVec p s) = 0
  · rw [hi,zero_mul,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem Config.p_space (d : Config U V W) : Space V (supp W d.p d.s) = rowLine d.s := by
  have he := row_le d.h d.p d.s d.hp
  have hh := (space_dim V (supp W d.p d.s)).trans_eq d.three
  exact (Submodule.eq_of_le_of_finrank_le he (hh.trans_eq (row_dim d.hs).symm)).symm

theorem Config.q_space (d : Config U V W) :
    rowLine d.t ≤ Space V (supp W d.q d.t) ∧ finrank K (Space V (supp W d.q d.t)) ≤ 4 :=
  ⟨row_le d.h d.q d.t d.hq,(space_dim V _).trans_eq d.four⟩

theorem trace_simple (p v : Vec K) (A : Mat K) : trace (vecMulVec p v * A) = v ⬝ᵥ (A *ᵥ p) := by
  rw [trace_mul_comm,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem Config.zero_out (d : Config U V W) (x : Vec K) (hp : x ⬝ᵥ d.p = 0)
    (hq : x ⬝ᵥ d.q = 0) : ∀ i ∉ d.J, x ᵥ* U i = 0 := by
  intro i hi
  rcases (d.off i).mp hi with h|h
  · obtain ⟨v,hv⟩ := d.pureP i h
    rw [← hv,vecMul_vecMulVec,hp,zero_smul]
  · obtain ⟨v,hv⟩ := d.pureQ i h
    rw [← hv,vecMul_vecMulVec,hq,zero_smul]

end R21.S2
