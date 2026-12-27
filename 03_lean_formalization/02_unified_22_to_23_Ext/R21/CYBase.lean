import R21.GDAxes
import R21.TReadsFields

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

def Along (u v : ProfileCol K) : Prop := ∃ q : K, q ≠ 0 ∧ u = q • v

structure Data (d : Alg21 K) (c : PhysicalAtom d.rotate) (ξ : Fin 21) (η : ProfileCol K) where
  u : Fin 21 → Kˣ
  J : (Mat K)ˣ
  a : ProfileCol K
  y : ProfileCol K
  h : ProfileCol K
  f : ProfileCol K
  hn : η ≠ 0
  hg : W72Generic d η
  stable : StableInput d η u J a y h f
  hξ : d.U ξ *ᵥ η ≠ 0
  hyξ : d.U ξ *ᵥ η ∈ K ∙ y

variable {c : PhysicalAtom d.rotate} {ξ : Fin 21}
namespace Data
variable (o : Data d c ξ η)
noncomputable abbrev x := o.J.val *ᵥ o.a
noncomputable abbrev σ := o.y ᵥ* (↑(o.J⁻¹) : Mat K)
noncomputable abbrev E := envelope (d.rescale o.u) η
theorem ay : o.y ⬝ᵥ o.a ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,_⟩ := o.stable
  exact ht
theorem yn : o.y ≠ 0 := fun h => o.ay (by rw [h,zero_dotProduct])
theorem an : o.a ≠ 0 := fun h => o.ay (by rw [h,dotProduct_zero])
theorem xn : o.x ≠ 0 := fun h => o.an ((Matrix.mulVec_injective_iff_isUnit.mpr o.J.isUnit)
  (h.trans (mulVec_zero _).symm))
theorem eval_x : o.σ ⬝ᵥ o.x = o.y ⬝ᵥ o.a := by
  rw [σ,x,← dotProduct_mulVec,mulVec_mulVec,Units.inv_mul,one_mulVec]
theorem σn : o.σ ≠ 0 := fun h => o.ay (by rw [← o.eval_x,h,zero_dotProduct])

theorem direction {Y : ProfileCol K} (h : d.U ξ *ᵥ η ∈ K ∙ Y) : Along o.y Y := by
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp o.hyξ
  have ht0 : t ≠ 0 := fun h0 => o.hξ (by rw [← ht,h0,zero_smul])
  have hr0 : r ≠ 0 := fun h0 => o.hξ (by rw [← hr,h0,zero_smul])
  exact ⟨r⁻¹*t,mul_ne_zero (inv_ne_zero hr0) ht0,by rw [← smul_smul,ht,← hr,inv_smul_smul₀ hr0]⟩

end Data

def Four (d : Alg21 K) (c : PhysicalAtom d.rotate) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ (ξ : Fin 21) (X Y A σ : ProfileCol K), (d.U ξ).rank ≤ 1 ∧
    X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧ σ ≠ 0 ∧
    R21.Joint.Dense (fun η => OpenAt p η ∧ ∃ o : Data d c ξ η,
      Along o.x X ∧ Along o.y Y ∧ Along o.a A ∧ Along o.σ σ)

def ConstantE (d : Alg21 K) (c : PhysicalAtom d.rotate) (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ (ξ : Fin 21) (X Y A σ : ProfileCol K) (E : Submodule K (Mat K)), (d.U ξ).rank ≤ 1 ∧
    X ≠ 0 ∧ Y ≠ 0 ∧ A ≠ 0 ∧ σ ≠ 0 ∧
    R21.Joint.Dense (fun η => OpenAt p η ∧ ∃ o : Data d c ξ η,
      Along o.x X ∧ Along o.y Y ∧ Along o.a A ∧ Along o.σ σ ∧ o.E = E)

theorem fixed_y {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hy : FixedDirections a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) :
    ∃ (ξ : Fin 21) (Y : ProfileCol K), (d.U ξ).rank ≤ 1 ∧ Y ≠ 0 ∧
      R21.Joint.Dense (fun η => OpenAt p η ∧ ∃ o : Data d c ξ η, Along o.y Y) := by
  obtain ⟨ξ,z,h,hξ⟩ := hy d hd c
  obtain ⟨Y,hY,hU⟩ := (fixed_or_moving (d.U ξ) _ h).resolve_right
    (fun he => (by omega : ¬ 2 ≤ (d.U ξ).rank) he.1)
  refine ⟨ξ,Y,hξ,hY,?_⟩
  intro q hq
  obtain ⟨η,hη,hp,u,J,b,y,f,g,hI,hn,he,_⟩ := h q hq
  obtain ⟨ht,hg⟩ := hr.2.1 η hp
  let o : Data d c ξ η := ⟨u,J,b,y,f,g,ht,(hg d hd).1.1.1,hI,hn,he⟩
  exact ⟨η,hη,hp,o,o.direction (hU η)⟩

end R21.CY

