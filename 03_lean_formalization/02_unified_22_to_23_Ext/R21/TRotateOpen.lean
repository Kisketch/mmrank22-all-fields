import R21.TOutsideRead
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem rotate_open (hθ : η ≠ 0) (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (k : Fin 21) (hk : k ∈ c.support)
    (hr : Rich d.rotate η) :
    ∃ P : MvPolynomial (Fin 3) K, P ≠ 0 ∧
    ∀ ξ, OpenAt P ξ → ∀ h : ProfileCol K, h ≠ 0 → ξ ⬝ᵥ h = 0 → h ⬝ᵥ c.first = 0 →
      ∀ i ∉ c.support, h ⬝ᵥ (d.V i *ᵥ η) ≠ 0 := by
  let I := {i : Fin 21 // i ∉ c.support}
  let T (i : I) := (d.V i.val *ᵥ η) ⨯₃ c.first
  let L (i : I) := poly (dotProductBilin K K (T i))
  have hL (i : I) : L i ≠ 0 := by
    have h0 : T i ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr
      (outside_read hθ b c e k hk hr i.val i.property)
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ h0
    intro he
    have hh := congrArg (MvPolynomial.eval v) he
    unfold L at hh
    rw [poly_eval,map_zero] at hh
    change T i ⬝ᵥ v = 0 at hh
    rw [dotProduct_comm,hv] at hh
    exact one_ne_zero hh
  refine ⟨∏ i : I, L i,Finset.prod_ne_zero_iff.mpr (fun i _ => hL i),?_⟩
  intro ξ hξ h hh hη hp i hi hz
  unfold OpenAt at hξ
  rw [map_prod] at hξ
  let j : I := ⟨i,hi⟩
  have h0 := Finset.prod_ne_zero_iff.mp hξ j (Finset.mem_univ j)
  unfold L at h0
  rw [poly_eval] at h0
  obtain ⟨r,hr'⟩ := cross_along _ _ _ hh hz hp
  apply h0
  change ((d.V i *ᵥ η) ⨯₃ c.first) ⬝ᵥ ξ = 0
  rw [hr',dotProduct_comm,dotProduct_smul,hη,smul_zero]

#print axioms rotate_open
end R21.Pole
