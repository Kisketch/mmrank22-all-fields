import R21.TAlignment
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem rescale_line (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i j k t : Fin 21) (l r : ProfileCol K) (q : K) (hq : q ≠ 0) (hl : l = q • r)
    (h : Aligned d c e i j k t l η) : Aligned d c e i j k t r η := by
  obtain ⟨h1,h2,h3,h4,h5,u,J,a,y,f,g,h6,h7,⟨z,hz,h8⟩,h9⟩ := h
  rw [hl,smul_dotProduct,smul_eq_mul] at h4 h5
  rw [hl,mulVec_smul] at h8
  refine ⟨h1,h2,h3,(mul_eq_zero.mp h4).resolve_left hq,(mul_eq_zero.mp h5).resolve_left hq,
    u,J,a,y,f,g,h6,h7,⟨q⁻¹ * z,mul_ne_zero (inv_ne_zero hq) hz,?_⟩,h9⟩
  rw [← smul_smul,← h8,inv_smul_smul₀ hq]

theorem dense_alignment [IsAlgClosed K] (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate) (i j k : Fin 21)
    (hk : ∀ b : PhysicalAtom d, k ∈ b.support) (P : ProfileCol K → Prop)
    (hd : R21.Joint.Dense (fun ξ => P ξ ∧ ξ ≠ 0 ∧ W72Generic d ξ ∧ SingleZero c i j k ξ)) :
    ∃ t G l, Identifies d e t G l ∧
      R21.Joint.Dense (fun ξ => P ξ ∧ SingleZero c i j k ξ ∧ Aligned d c e i j k t l ξ) := by
  obtain ⟨_,_,_,_,_,hs,_⟩ := hd 1 one_ne_zero
  have hi : i ∈ c.support := by rw [hs];simp
  let S := poly (readForm (d.U i) c.last)
  have hS : S ≠ 0 := by
    intro hz
    have hh := congrArg (MvPolynomial.eval c.first) hz
    unfold S at hh
    rw [poly_eval,map_zero] at hh
    apply hi
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val i = 0
    rw [Coefficients.alpha_hyperplaneInput_apply]
    exact hh
  let F := fun z : Fin 21 × Set (Fin 21) => fun ξ =>
    P ξ ∧ SingleZero c i j k ξ ∧ ∃ l, Identifies d e z.1 z.2 l ∧ Aligned d c e i j k z.1 l ξ
  have hF : R21.Joint.Dense (fun ξ => ∃ z, F z ξ) := by
    intro p hp
    obtain ⟨ξ,hξ,hP,hn,hg,hs'⟩ := hd (p*S) (mul_ne_zero hp hS)
    unfold OpenAt at hξ
    rw [map_mul] at hξ
    have hz := right_ne_zero_of_mul hξ
    unfold S at hz
    rw [poly_eval] at hz
    obtain ⟨t,G,l,hid,ha⟩ := alignment hn hg c e i j k hk hs' hz
    exact ⟨ξ,left_ne_zero_of_mul hξ,(t,G),hP,hs',l,hid,ha⟩
  obtain ⟨⟨t,G⟩,hh⟩ := dense_finite (P := F) hF
  obtain ⟨_,_,_,_,r,hr,_⟩ := hh 1 one_ne_zero
  refine ⟨t,G,r,hr,?_⟩
  intro p hp
  obtain ⟨ξ,hξ,hP,hs',l,hl,ha⟩ := hh p hp
  obtain ⟨q,hq⟩ := hr.2.2 l hl.2.1
  have hq0 : q ≠ 0 := fun h0 => hl.1 (by rw [hq,h0,zero_smul])
  exact ⟨ξ,hξ,hP,hs',rescale_line c e i j k t l r q hq0 hq ha⟩

theorem dense_annihilate (U : Mat K) (l : ProfileCol K)
    (h : R21.Joint.Dense (fun ξ => l ⬝ᵥ (U *ᵥ ξ) = 0)) : l ᵥ* U = 0 := by
  have he := dense_poly h (poly (readForm U l)) (by intro ξ hξ;rw [poly_eval];exact hξ)
  funext i
  have hh := congrArg (MvPolynomial.eval (Pi.single i 1)) he
  rw [poly_eval,map_zero] at hh
  change l ⬝ᵥ (U *ᵥ Pi.single i 1) = 0 at hh
  rwa [dotProduct_mulVec,dotProduct_single,mul_one] at hh

#print axioms rescale_line
#print axioms dense_alignment
#print axioms dense_annihilate
end R21.Pole
