import R21.HNotBoth
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Data
variable (H : Data d c e ξ i η)

def Silent (Q : ProfileCol K) (j : Fin 21) : Prop :=
  H.h ⬝ᵥ (d.V j *ᵥ H.secondAxis) = 0 ∧ H.f ⬝ᵥ (d.V j *ᵥ H.secondAxis) + Q ⬝ᵥ (d.V j *ᵥ H.inputAxis) = 0

theorem difference {Q : ProfileCol K} {j k : Fin 21} (hj : H.Silent Q j) (hk : H.Silent Q k)
    (t : K) (he : d.V j *ᵥ H.inputAxis = t • (d.V k *ᵥ H.inputAxis))
    (ha : Avoids η (d.V j - t • d.V k)) : (d.V j - t • d.V k) *ᵥ H.secondAxis = 0 := by
  apply diff_zero _ ha H.h H.f H.hn H.hp.1 H.hp.2.1 H.hp.2.2.1
  · rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,hj.1,hk.1,smul_zero,sub_zero]
  have hh := hj.2
  rw [he,dotProduct_smul,smul_eq_mul] at hh
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination hh - t * hk.2

theorem kill_zero {Q : ProfileCol K} {j : Fin 21} (hj : H.Silent Q j)
    (he : d.V j *ᵥ H.inputAxis = 0) (ha : Avoids η (d.V j)) : d.V j *ᵥ H.secondAxis = 0 := by
  apply diff_zero _ ha H.h H.f H.hn H.hp.1 H.hp.2.1 H.hp.2.2.1 _ hj.1
  have hh := hj.2
  rwa [he,dotProduct_zero,add_zero] at hh

theorem projected_line {Q : ProfileCol K} {j k : Fin 21} (hj : H.Silent Q j) (hk : H.Silent Q k)
    (t : K) (he : d.V j *ᵥ H.inputAxis = t • (d.V k *ᵥ H.inputAxis))
    (ha : Avoids η (d.V j - t • d.V k)) (hi : LinearIndependent K ![d.V j,d.V k])
    (z : ProfileCol K) (hz : (d.V j - t • d.V k) *ᵥ z = 0)
    (hs : LinearIndependent K ![H.inputAxis,H.secondAxis]) :
    z ∈ Submodule.span K {H.inputAxis,H.secondAxis} := by
  let M := d.V j - t • d.V k
  have hn : M ≠ 0 := by
    intro hh
    have hLI := linearIndependent_fin2.mp hi
    exact hLI.2 t (sub_eq_zero.mp hh).symm
  have hk' : M.mulVecLin.ker ≠ ⊤ := by
    intro htop
    apply hn
    ext r u
    have h0 : M *ᵥ Pi.single u 1 = 0 := LinearMap.mem_ker.mp
      (show Pi.single u 1 ∈ M.mulVecLin.ker by rw [htop];exact Submodule.mem_top)
    simpa [mulVec,dotProduct,Pi.single_apply] using congrFun h0 r
  have hd := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hk')
  rw [finrank_top,show finrank K (ProfileCol K) = 3 by simp [ProfileCol]] at hd
  have hle : Submodule.span K (Set.range ![H.inputAxis,H.secondAxis]) ≤ M.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    fin_cases l
    · change (d.V j - t • d.V k) *ᵥ H.inputAxis = 0
      rw [sub_mulVec,smul_mulVec,he,sub_self]
    exact H.difference hj hk t he ha
  have hl := Submodule.finrank_mono hle
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hs,Fintype.card_fin] at hl ⊢
    omega)
  rw [show Set.range ![H.inputAxis,H.secondAxis] = {H.inputAxis,H.secondAxis} by ext v;simp [or_comm]] at heq
  rw [heq]
  exact hz

#print axioms difference
#print axioms kill_zero
#print axioms projected_line
end Data
end R21.Solo
