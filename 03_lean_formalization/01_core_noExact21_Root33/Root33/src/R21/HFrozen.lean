import R21.HSafe
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable (A : Axes d c e ξ i) (H : Data d c e ξ i η)

theorem pair_independent (hg : A.Good η) : LinearIndependent K ![H.inputAxis,H.secondAxis] := by
  have hne := H.anchor_active A.j A.hj (hg.2.2.1 A.j A.hj)
  have h0 : d.V A.j *ᵥ H.inputAxis = 0 := H.hkill _ A.hj A.hji
  rw [linearIndependent_fin2]
  refine ⟨fun (h : H.secondAxis = 0) => hne (by rw [h,mulVec_zero]),?_⟩
  intro r hr
  change r • H.secondAxis = H.inputAxis at hr
  rw [← hr,mulVec_smul] at h0
  exact H.x_ne (by rw [← hr,(smul_eq_zero.mp h0).resolve_right hne,zero_smul])

theorem fixed_kernel [IsAlgClosed K] (hg : A.Good η) (hs : A.Safe η) (E : Relations A H) :
    ∃ j k : Fin 21, (j = A.r ∧ k = A.t ∨ j = A.t ∧ k = A.r) ∧
      d.V k *ᵥ A.x ≠ 0 ∧ ∃ q : K, d.V j *ᵥ A.x = q • (d.V k *ᵥ A.x) := by
  obtain ⟨hor,hn⟩ := A.one_survives H hg hs E
  by_cases ht : d.V A.t *ᵥ A.x = 0
  · exact ⟨A.t,A.r,Or.inr ⟨rfl,rfl⟩,hor.resolve_right (not_not.mpr ht),0,by rw [ht,zero_smul]⟩
  rw [linearIndependent_fin2] at hn
  push Not at hn
  obtain ⟨q,hq⟩ := hn ht
  exact ⟨A.r,A.t,Or.inl ⟨rfl,rfl⟩,ht,q,hq.symm⟩

theorem order {j k : Fin 21} (E : Relations A H)
    (ho : j = A.r ∧ k = A.t ∨ j = A.t ∧ k = A.r) :
    H.Silent E.Q j ∧ H.Silent E.Q k ∧ LinearIndependent K ![d.V j,d.V k] ∧
    E.R ⬝ᵥ (d.V k *ᵥ H.inputAxis) = 0 := by
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨E.hsr,E.hst,A.hli,E.hrt⟩
  exact ⟨E.hst,E.hsr,by
    simpa using A.hli.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective,E.hrr⟩

theorem fixed_solutions {j k : Fin 21} (hg : A.Good η) (E : Relations A H)
    (ho : j = A.r ∧ k = A.t ∨ j = A.t ∧ k = A.r) (q : K)
    (he : d.V j *ᵥ A.x = q • (d.V k *ᵥ A.x))
    (ha : Avoids η (d.V j - q • d.V k)) :
    (d.V j - q • d.V k) *ᵥ H.secondAxis = 0 ∧
    ∀ z, (d.V j - q • d.V k) *ᵥ z = 0 →
      ∃ r s : K, r • A.x + s • H.secondAxis = z := by
  obtain ⟨h1,h2,h3,_⟩ := A.order H E ho
  obtain ⟨r,_,hr⟩ := H.x_fixed A.x A.hx A.hW
  have he' : d.V j *ᵥ H.inputAxis = q • (d.V k *ᵥ H.inputAxis) := by
    rw [hr,mulVec_smul,mulVec_smul,he,smul_comm]
  refine ⟨H.difference h1 h2 q he' ha,?_⟩
  intro z hz
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp
    (H.projected_line h1 h2 q he' ha h3 z hz (A.pair_independent H hg))
  exact ⟨a*r,b,by rwa [hr,smul_smul] at hab⟩

#print axioms pair_independent
#print axioms fixed_kernel
#print axioms fixed_solutions
end Axes
end R21.Solo
