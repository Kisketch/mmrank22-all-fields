import R21.SActual

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u v
namespace R21.S2
variable {K : Type u} [Field K] {U V W : Terms K} {L : Type v} [Field L]

def liftV (f : K →+* L) (x : Fin 3 → K) : Fin 3 → L := fun i => f (x i)

theorem lift_ne (f : K →+* L) (x : Fin 3 → K) (hx : x ≠ 0) : liftV f x ≠ 0 := by
  intro he
  apply hx
  funext i
  apply f.injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun he i

theorem lift_dot (f : K →+* L) (x y : Fin 3 → K) :
    liftV f x ⬝ᵥ liftV f y = f (x ⬝ᵥ y) := by simp [liftV,dotProduct,map_sum]

theorem lift_outer (f : K →+* L) (x y : Fin 3 → K) :
    vecMulVec (liftV f x) (liftV f y) = (vecMulVec x y).map f := by
  ext i j
  simp [vecMulVec,liftV]

theorem supp_eq (f : K →+* L) (W : Terms K) (x y : Fin 3 → K) :
    supp (extendTerms f W) (liftV f x) (liftV f y) = supp W x y := by
  ext i
  change trace ((W i).map f * vecMulVec (liftV f x) (liftV f y)) ≠ 0 ↔ _
  rw [lift_outer,← Matrix.map_mul,← AddMonoidHom.map_trace]
  change f (trace (W i * vecMulVec x y)) ≠ 0 ↔ trace (W i * vecMulVec x y) ≠ 0
  exact map_ne_zero_iff f f.injective

def Config.extend (d : Config U V W) (f : K →+* L) :
    Config (extendTerms f U) (extendTerms f V) (extendTerms f W) := by
  refine ⟨d.h.extend f,liftV f d.p,liftV f d.q,liftV f d.s,liftV f d.t,
    lift_ne f _ d.hp,lift_ne f _ d.hq,lift_ne f _ d.hs,lift_ne f _ d.ht,?_,?_,?_,?_,?_,?_⟩
  · have h1 : d.q ∉ K ∙ d.p := by
      intro hm
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
      exact d.ind c hc.symm
    obtain ⟨r,hrq,hrp⟩ := sep d.q d.p h1
    intro c he
    have hh := lift_dot f r d.q
    rw [he,dotProduct_smul,lift_dot,hrp,hrq,map_one,map_zero,smul_zero] at hh
    exact zero_ne_one hh
  · rw [supp_eq,supp_eq];exact d.dis
  · rw [supp_eq];exact d.three
  · rw [supp_eq];exact d.four
  · intro i hi
    rw [supp_eq] at hi
    obtain ⟨a,ha⟩ := d.pureP i hi
    exact ⟨liftV f a,by rw [lift_outer,ha];rfl⟩
  · intro i hi
    rw [supp_eq] at hi
    obtain ⟨a,ha⟩ := d.pureQ i hi
    exact ⟨liftV f a,by rw [lift_outer,ha];rfl⟩

theorem Config.reduce (d : Config U V W)
    (hb : Plane (AlgebraicClosure K)) (hm : Meet (AlgebraicClosure K)) : False :=
  (d.extend (algebraMap K (AlgebraicClosure K))).impossible hb hm

end R21.S2
