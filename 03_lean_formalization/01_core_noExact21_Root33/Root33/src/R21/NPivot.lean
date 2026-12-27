import R21.NSharp
import R21.CYRow
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

variable {c : PhysicalAtom d.rotate} {ξ : Fin 21}
theorem raw_axis (s : Fin 21 → Kˣ) (y : ProfileCol K) :
    axisSet (d.rescale s) η y = axisSet d η y := by
  ext i
  change (((s i)⁻¹).val • d.U i) *ᵥ η ∈ K ∙ y ↔ d.U i *ᵥ η ∈ K ∙ y
  rw [smul_mulVec]
  constructor
  · intro h
    have hh := Submodule.smul_mem _ (s i).val h
    rwa [smul_smul,Units.mul_inv,one_smul] at hh
  exact fun h => Submodule.smul_mem _ _ h

theorem two_pivots [IsAlgClosed K] (o : CY.Data d c ξ η) :
    2 ≤ ({j | d.U j *ᵥ η ∈ K ∙ o.y} : Set (Fin 21)).ncard := by
  obtain ⟨core,b,z,A,B,hf,ht,_,hy,ha,_,hp,_,_,hE,_⟩ := o.stable
  let D := d.rescale o.u
  have hax : AxisForm D η o.J o.a o.y := fun C hC => (hE C).mp hC
  have hd : finrank K (coordinateHyperplane o.y) = 2 :=
    Nat.add_right_cancel (finrank_coordinateHyperplane_add_one o.y hy)
  obtain ⟨u,hu,v,hv,hi⟩ := independent_in_plane _ hd.ge
  have h4 := cost_four o.hn core hf ht o.J o.a o.y o.h o.f z.val ha hp u v hu hv
  have hj : ξ ∈ axisSet D η o.y := by rw [raw_axis];exact o.hyξ
  have h2 := sharp_axis_count o.hn core hf ht o.J o.a o.y o.h o.f z.val ha hp hax u v hu hv hi
    ((w72_generic_rescale d o.u η).mpr o.hg) ξ hj (o.v_ne ξ)
  have hh := h4.trans h2
  rw [raw_axis] at hh
  exact Nat.le_of_add_le_add_left (show 2 + 2 ≤ 2 + (axisSet d η o.y).ncard from hh)

theorem other_pivot [IsAlgClosed K] (o : CY.Data d c ξ η) (i : Fin 21) :
    ∃ j : Fin 21, j ≠ i ∧ d.U j *ᵥ η ∈ K ∙ o.y := by
  by_contra! h
  have hl : {j | d.U j *ᵥ η ∈ K ∙ o.y} ⊆ ({i} : Set (Fin 21)) := by
    intro j hj
    by_contra hn
    exact h j hn hj
  have hh := (two_pivots o).trans (Set.ncard_le_ncard hl)
  simp at hh

#print axioms two_pivots
#print axioms other_pivot
end R21.Terminal
