import R21.HShifted
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
theorem complete_basis (a b : ProfileCol K) (hi : LinearIndependent K ![a,b]) :
    ∃ B : Basis (Fin 3) K (ProfileCol K), B 0 = a ∧ B 1 = b := by
  let M := Submodule.span K (Set.range ![a,b])
  have hlt : M < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have hh : finrank K M = 2 := by unfold M;rw [finrank_span_eq_card hi,Fintype.card_fin]
    rw [he,finrank_top,show finrank K (ProfileCol K) = 3 by simp [ProfileCol]] at hh
    omega
  obtain ⟨n,_,hn⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨L,hL,hm⟩ := M.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hz (i : Fin 2) : L (![a,b] i) = 0 := by
    have hh : L (![a,b] i) ∈ M.map L := ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    rwa [hm,Submodule.mem_bot] at hh
  obtain ⟨B,h0,h1,_⟩ := make_basis a b n L (hz 0) (hz 1) hL hi
  exact ⟨B,h0,h1⟩

theorem vec_expand (B : Basis (Fin 3) K (ProfileCol K)) (g t : ProfileCol K) :
    t ⬝ᵥ g = B.coord 0 t * (g ⬝ᵥ B 0) + B.coord 1 t * (g ⬝ᵥ B 1) +
      B.coord 2 t * (g ⬝ᵥ B 2) := by rw [dotProduct_comm,eval_basis]

theorem ratio_eval (B : Basis (Fin 3) K (ProfileCol K)) (g t v : ProfileCol K)
    (hg : t ⬝ᵥ g = 0) (h0 : g ⬝ᵥ B 0 = 0) :
    (g ⬝ᵥ v) * B.coord 2 t =
      (g ⬝ᵥ B 1) * (B.coord 1 v * B.coord 2 t - B.coord 2 v * B.coord 1 t) := by
  rw [vec_expand B g,h0,mul_zero,zero_add] at hg
  rw [eval_basis B g v,h0,mul_zero,zero_add]
  linear_combination B.coord 2 v * hg

theorem ratio_eval' (B : Basis (Fin 3) K (ProfileCol K)) (g t v : ProfileCol K)
    (hg : t ⬝ᵥ g = 0) (h1 : g ⬝ᵥ B 1 = 0) :
    (g ⬝ᵥ v) * B.coord 2 t =
      (g ⬝ᵥ B 0) * (B.coord 0 v * B.coord 2 t - B.coord 2 v * B.coord 0 t) := by
  rw [vec_expand B g,h1,mul_zero,add_zero] at hg
  rw [eval_basis B g v,h1,mul_zero,add_zero]
  linear_combination B.coord 2 v * hg

theorem two_zeros (B : Basis (Fin 3) K (ProfileCol K)) (g t : ProfileCol K)
    (hg : t ⬝ᵥ g = 0) (h0 : g ⬝ᵥ B 0 = 0) (h1 : g ⬝ᵥ B 1 = 0)
    (ht : B.coord 2 t ≠ 0) : g = 0 := by
  funext j
  have hh := ratio_eval B g t (Pi.single j 1) hg h0
  rw [dotProduct_single,mul_one,h1,zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_right ht

#print axioms complete_basis
#print axioms ratio_eval
#print axioms ratio_eval'
#print axioms two_zeros
end R21.Solo
