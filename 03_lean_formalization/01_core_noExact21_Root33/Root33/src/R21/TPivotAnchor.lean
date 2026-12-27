import R21.TPivotIdentified
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem pivot_on_anchor [IsAlgClosed K] (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i : Fin 21) (hi : i ∈ c.support)
    (hd : R21.Joint.Dense (fun ξ => ξ ≠ 0 ∧ W72Generic d ξ ∧ PivotAt d c i false ξ)) :
    (d.U i).rank ≤ 1 := by
  have hsp : c.last ⬝ᵥ (d.U i *ᵥ c.first) ≠ 0 := by
    change d.toCoefficients.alpha (hyperplaneInput c.first c.last).val i ≠ 0 at hi
    rwa [Coefficients.alpha_hyperplaneInput_apply] at hi
  let F := fun z : Fin 21 × Set (Fin 21) => fun ξ => ∃ l,
    Identifies d e z.1 z.2 l ∧ l ⬝ᵥ (d.U i *ᵥ ξ) = 0 ∧
    (l ⬝ᵥ (d.U i *ᵥ c.first) = 0 → d.U i *ᵥ ξ ∈ Submodule.span K {d.U i *ᵥ c.first})
  have hF : R21.Joint.Dense (fun ξ => ∃ z, F z ξ) := by
    have hne : readForm (d.U i) c.last ≠ 0 := fun h => hsp (DFunLike.congr_fun h _)
    intro q hq
    obtain ⟨ξ,hξ,⟨hn,hg,hp⟩,hs⟩ := dense_avoid hd _ hne q hq
    obtain ⟨t,G,l,hid,hh⟩ := pivot_identified hn hg c e i hi hp hs
    exact ⟨ξ,hξ,(t,G),l,hid,hh⟩
  obtain ⟨z,hz⟩ := dense_finite (P := F) hF
  obtain ⟨_,_,r,hr,_⟩ := hz 1 one_ne_zero
  have he (l) (hl : Identifies d e z.1 z.2 l) : ∃ m : K, m ≠ 0 ∧ l = m • r := by
    obtain ⟨m,hm⟩ := hr.2.2 l hl.2.1
    exact ⟨m,fun h => hl.1 (by rw [hm,h,zero_smul]),hm⟩
  have hrU : r ᵥ* d.U i = 0 := by
    apply dense_annihilate
    intro q hq
    obtain ⟨ξ,hξ,l,hl,hh,_⟩ := hz q hq
    obtain ⟨m,hm,heq⟩ := he l hl
    rw [heq,smul_dotProduct,smul_eq_mul] at hh
    exact ⟨ξ,hξ,(mul_eq_zero.mp hh).resolve_left hm⟩
  let M := Submodule.span K {d.U i *ᵥ c.first}
  obtain ⟨q,hq,hgood⟩ := polynomial_open_matrixSubspaceGeneric (fun _ : Unit => d.U i) (fun _ : Unit => M)
  obtain ⟨ξ,hξ,l,hl,_,hi'⟩ := hz q hq
  obtain ⟨m,_,heq⟩ := he l hl
  have hx := hi' (by rw [heq,smul_dotProduct,dotProduct_mulVec,hrU,zero_dotProduct,smul_zero])
  have hle : (d.U i).mulVecLin.range ≤ M := by
    rintro _ ⟨w,rfl⟩
    exact hgood ξ hξ () () hx w
  have hp : d.U i *ᵥ c.first ≠ 0 := fun h => hsp (by rw [h,dotProduct_zero])
  have hh := Submodule.finrank_mono hle
  unfold M at hh
  rwa [Matrix.finrank_range_mulVecLin,finrank_span_singleton hp] at hh

#print axioms pivot_on_anchor
end R21.Pole
