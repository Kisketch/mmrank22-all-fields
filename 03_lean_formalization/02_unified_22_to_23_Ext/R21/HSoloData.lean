import R21.TNonzeroG
import R21.TGauge
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

structure Data (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i : Fin 21) (η : ProfileCol K) where
  u : Fin 21 → Kˣ
  J : (Mat K)ˣ
  a : ProfileCol K
  y : ProfileCol K
  h : ProfileCol K
  f : ProfileCol K
  core : (d.rescale u).NormalizedHyperplaneCore
  b : PhysicalAtom d
  z : second (d.rescale u) η
  A : Module.End K (PlaneV y)
  B : Module.End K (PlaneV y)
  hn : η ≠ 0
  hg : W72Generic d η
  hf : core.F = coordinateHyperplane η
  ht : profile (d.rescale u) η = (2,4,1)
  hi : i ∈ c.support
  ha : y ⬝ᵥ a ≠ 0
  hsy : c.last ⬝ᵥ y = 0
  hty : y ⬝ᵥ ((↑(J⁻¹) : Mat K) *ᵥ e.first) ≠ 0
  hY : d.U ξ *ᵥ η ∈ Submodule.span K {y}
  hY0 : d.U ξ *ᵥ η ≠ 0
  hh : h ⬝ᵥ c.first ≠ 0
  hfp : f ⬝ᵥ c.first = 0
  hxi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0
  hkill : ∀ j ∈ c.support, j ≠ i → d.V j *ᵥ (J.val *ᵥ a) = 0
  hp : PairEq (d.rescale u) η J a y h f z.val
  hax : AxisForm (d.rescale u) η J a y
  hz : z ≠ 0
  hB : B ≠ 0
  hobs : ∀ v, R21.Joint.OneRead (d.rescale u) η J a h f v.val (A v).val (B v).val
  hbx : b.last ⬝ᵥ (J.val *ᵥ a) = 0
  hli : LinearIndependent K ((d.rescale u).toCoefficients.physicalContraction η)

theorem make_data [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i : Fin 21) (hi : i ∈ c.support) (hsy : c.last ᵥ* d.U ξ = 0)
    (hs : RaisedSolo d c e ξ i η) : Nonempty (Data d c e ξ i η) := by
  obtain ⟨u,J,a,y,h,f,hI,hne,hY,hh,hxi,hkill,hT⟩ := hs
  obtain ⟨core,b,z,A,B,hf,ht,ha,hy,hya,hz,hp,_,ho,he,_,hbx,_,_,hli,_⟩ := hI
  let D := d.rescale u
  let C := shifted c u
  let E := thirdShift e u
  have haxis : AxisForm D η J a y := fun T hT => (he T).mp hT
  obtain ⟨k,hk,hke⟩ := adjacent c e
  have hik : i ≠ k := by
    intro heq
    have hb := common b c e hk hke
    subst k
    apply hxi
    funext j
    have hm := (mem_matricesInto _ _).mp (b.V_mem hb) (show d.V i j ∈ (d.V i).vecMulLinear.range from
      ⟨Pi.single j 1,by simp;rfl⟩)
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
    change d.V i j ⬝ᵥ (J.val *ᵥ a) = 0
    rw [← hr,smul_dotProduct,hbx,smul_zero]
  have hi' : i ∈ C.support := by rw [shifted_support];exact hi
  have hk' : k ∈ C.support := by rw [shifted_support];exact hk
  have hg' := nonzero_g hn core hf J a y h f z.val hp hya A B ho C E hh hT hi' hk' hke hik hxi
  obtain ⟨N,a',f',A',B',hx,hya',hfp,hT',_,hp',hax,hB',ho'⟩ :=
    gauge hn core hf ht J a y h f z.val hya hp haxis c.first e.first hh hg' hT
  have hy' : c.last ⬝ᵥ y = 0 := by
    obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp hY
    have hm0 : m ≠ 0 := fun h0 => hne (by rw [← hm,h0,zero_smul])
    have h0 : c.last ⬝ᵥ (d.U ξ *ᵥ η) = 0 := by rw [dotProduct_mulVec,hsy,zero_dotProduct]
    rw [← hm,dotProduct_smul,smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hm0
  exact ⟨⟨u,N,a',y,h,f',core,b,z,A',B',hn,hg,hf,ht,hi,hya',hy',hT',hY,hne,hh,hfp,
    by rwa [hx],by rw [hx];exact hkill,hp',hax,hz,hB',ho',by rwa [hx],hli⟩⟩

theorem dense_data [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate) (ξ : Fin 21)
    (hs : SoloCase d c ξ p) :
    ∃ i ∈ c.support, R21.Joint.Dense (fun η => OpenAt p η ∧ Nonempty (Data d c e ξ i η)) := by
  obtain ⟨hz,_,he,i,hi,hh⟩ := hs
  have h := raise_solo hr hd c e ξ i he hh
  refine ⟨i,hi,?_⟩
  intro q hq
  obtain ⟨t,ht,hp,hR⟩ := h q hq
  obtain ⟨hn,hg⟩ := hr.2.1 t hp
  exact ⟨t,ht,hp,make_data hn (hg d hd).1.1.1 c e ξ i hi hz hR⟩

#print axioms make_data
#print axioms dense_data
end R21.Solo
