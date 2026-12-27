import R21.NRestricted
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Terminal
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.GD

structure Fiber (d : Alg21 K) (η : ProfileCol K) where
  core : d.NormalizedHyperplaneCore
  J : (Mat K)ˣ
  a : ProfileCol K
  y : ProfileCol K
  h : ProfileCol K
  f : ProfileCol K
  ζ : Fin 21 → K
  b : PhysicalAtom d
  u : ProfileCol K
  v : ProfileCol K
  hn : η ≠ 0
  hg : W72Generic d η
  hf : core.F = coordinateHyperplane η
  ht : profile d η = (2,4,1)
  ha : y ⬝ᵥ a ≠ 0
  hp : PairEq d η J a y h f ζ
  hax : AxisForm d η J a y
  hb : a ⬝ᵥ b.first = 0
  hl : LinearIndependent K (d.toCoefficients.physicalContraction η)
  hu : y ⬝ᵥ u = 0
  hv : y ⬝ᵥ v = 0
  hi : LinearIndependent K ![u,v]
  vanish : ∀ i ∈ axisSet d η y, f ⬝ᵥ (d.V i *ᵥ (J.val *ᵥ v)) = 0
  size : 2 ≤ (axisSet d η y).ncard

theorem build_fiber [IsAlgClosed K] {c : PhysicalAtom d.rotate} {ξ : Fin 21}
    (o : CY.Data d c ξ η) :
    ∃ C : Fiber (d.rescale o.u) η, C.J = o.J ∧ C.a = o.a ∧ C.y = o.y := by
  obtain ⟨core,b,z,A,B,hf,ht,_,hy,ha,_,hp,hB,hobs,hE,hb,_,_,_,hli,_⟩ := o.stable
  let D := d.rescale o.u
  have hx : AxisForm D η o.J o.a o.y := fun M hM => (hE M).mp hM
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp hB
  have hv : (B w).val ≠ 0 := fun he => hw (Subtype.ext he)
  have hd : finrank K (coordinateHyperplane o.y) = 2 :=
    Nat.add_right_cancel (finrank_coordinateHyperplane_add_one o.y hy)
  have hlt : K ∙ (B w).val < coordinateHyperplane o.y := by
    apply lt_of_le_of_ne
    · rw [Submodule.span_singleton_le_iff_mem]; exact (B w).property
    intro he
    rw [← he,finrank_span_singleton hv] at hd
    omega
  obtain ⟨u,hu,hun⟩ := IsConcreteLE.exists_of_lt hlt
  have hi : LinearIndependent K ![u,(B w).val] := linearIndependent_fin2.mpr
    ⟨hv,fun r he => hun (Submodule.mem_span_singleton.mpr ⟨r,he⟩)⟩
  have hs : 2 ≤ (axisSet D η o.y).ncard := by rw [raw_axis];exact two_pivots o
  refine ⟨⟨core,o.J,o.a,o.y,o.h,o.f,z.val,b.rescale o.u,u,(B w).val,o.hn,
    (w72_generic_rescale d o.u η).mpr o.hg,hf,ht,ha,hp,hx,hb,hli,hu,(B w).property,hi,?_,hs⟩,rfl,rfl,rfl⟩
  intro i h
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  have h1 := core.one_mem
  rw [hf] at h1
  obtain ⟨l,hl⟩ := D.exists_normalizing_row η o.hn h1
  have hr0 : r ≠ 0 := by
    intro he
    have hh := hl i
    rw [← hr,he,zero_smul,dotProduct_zero] at hh
    exact zero_ne_one hh
  have kill (s : PlaneV o.y) : s.val ⬝ᵥ (D.U i *ᵥ η) = 0 := by
    rw [← hr,dotProduct_smul,dotProduct_comm,show o.y ⬝ᵥ s.val = 0 from s.property,smul_zero]
  have he := hp.2.2.2 i (A w).val
  rw [show o.y ⬝ᵥ (A w).val = 0 from (A w).property,kill,zero_mul,zero_mul,add_zero] at he
  have hm := hobs w i
  rw [he,zero_add,kill,zero_mul,add_zero,← hr,dotProduct_smul,smul_eq_mul,dotProduct_comm o.a o.y] at hm
  exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hr0 ha)

#print axioms build_fiber
end R21.Terminal
