import R21.GDVisibility
import R21.TZeroTop
import R21.TLastLive

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

structure Column (d : Alg21 K) (c : PhysicalAtom d.rotate) (ξ i j : Fin 21)
    (η : ProfileCol K) where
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
  hj : j ∈ c.support
  hij : i ≠ j
  ha : a ≠ 0
  hy : y ≠ 0
  hya : y ⬝ᵥ a ≠ 0
  hsy : c.last ⬝ᵥ y ≠ 0
  hY : d.U ξ *ᵥ η ∈ Submodule.span K {y}
  hY0 : d.U ξ *ᵥ η ≠ 0
  hh : h ⬝ᵥ c.first ≠ 0
  hfp : f ⬝ᵥ c.first = 0
  hxi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0
  hxj : d.V j *ᵥ (J.val *ᵥ a) ≠ 0
  hp : PairEq (d.rescale u) η J a y h f z.val
  hax : AxisForm (d.rescale u) η J a y
  hz : z ≠ 0
  hB : B ≠ 0
  hobs : ∀ v, R21.Joint.OneRead (d.rescale u) η J a h f v.val (A v).val (B v).val
  hab : a ⬝ᵥ b.first = 0
  hbx : b.last ⬝ᵥ (J.val *ᵥ a) = 0
  hli : LinearIndependent K ((d.rescale u).toCoefficients.physicalContraction η)
  hind : LinearIndependent K ![(d.rescale u).U i *ᵥ η,(d.rescale u).U j *ᵥ η]

theorem make_column [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (c : PhysicalAtom d.rotate) (ξ i j : Fin 21) (hi : i ∈ c.support) (hj : j ∈ c.support)
    (hne : i ≠ j) (hd : DoubleAt d c ξ i j η) : Nonempty (Column d c ξ i j η) := by
  obtain ⟨u,J,a,y,h,f,hI,hne',hY,hh,hxi,hxj⟩ := hd
  obtain ⟨core,b,z,A,B,hf,ht,ha,hy,hya,hz,hp,_,_,he,hab,hbx,_,_,hli,_⟩ := hI
  let D := d.rescale u
  let C := shifted c u
  have hi' : i ∈ C.support := by rw [shifted_support];exact hi
  have hj' : j ∈ C.support := by rw [shifted_support];exact hj
  have haxis : AxisForm D η J a y := fun T hT => (he T).mp hT
  obtain ⟨hgp,hsy,hind⟩ := visibility hn ((w72_generic_rescale d u η).mpr hg) core hf ht
    J a y h f ha hy haxis z.val hp (b.rescale u) C hab hbx hh hi' hj' hne hxi hxj
  obtain ⟨N,a',f',A',B',hx,hya',hfp,hscale,_,hp',hax,hB',ho'⟩ :=
    gauge_double hn core hf ht J a y h f z.val hya hp haxis c.first hh hgp
  have hab' : a' ⬝ᵥ b.first = 0 := by
    obtain ⟨q,hq⟩ := hscale
    rw [hq,smul_dotProduct,hab,smul_zero]
  exact ⟨⟨u,N,a',y,h,f',core,b,z,A',B',hn,hg,hf,ht,hi,hj,hne,
    fun e => hya' (by rw [e,dotProduct_zero]),hy,hya',hsy,hY,hne',hh,hfp,
    by rwa [hx],by rwa [hx],hp',hax,hz,hB',ho',hab',by rwa [hx],hli,hind⟩⟩

end R21.GD

