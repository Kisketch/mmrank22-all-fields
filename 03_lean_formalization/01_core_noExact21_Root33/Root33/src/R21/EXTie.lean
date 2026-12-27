import R21.EXStation
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
abbrev PairIx := Fin 3 × Fin 3
def bracket (u v : Col K) (a : PairIx) := u a.1 * v a.2 - u a.2 * v a.1

def Linked (x : Col K) (S : Submodule K (Box K)) (f g : Box K → Col K) : Prop :=
  ∀ T ∈ S, ∀ U ∈ S, ∀ a b : PairIx,
    bracket x (f T) a * bracket x (g U) b = bracket x (f U) b * bracket x (g T) a

def Tied (d : Full K) (S : Submodule K (Box K)) (x : Col K) : Prop :=
  ∀ i j, Linked x S (d.toCoefficients.physicalContraction x i)
    (d.toCoefficients.physicalContraction x j)

def General (d : Full K) (x : Col K) : Prop :=
  ∀ J : Set (Fin 21), Tied d (Submodule.span K (d.W '' J)) x →
    ∀ y, Tied d (Submodule.span K (d.W '' J)) y

theorem bracket_shift {x v w : Col K} {c : K} (h : v - c • w ∈ K ∙ x)
    (a : PairIx) : bracket x v a = c * bracket x w a := by
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp h
  have h1 := congrFun hk a.1
  have h2 := congrFun hk a.2
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h1 h2
  unfold bracket
  linear_combination x a.2 * h1 - x a.1 * h2

theorem Defect.link (p : Defect d η) : Tied d (L d η) η := by
  obtain ⟨F,hF,hFn⟩ := (response d η).ne_bot_iff.mp (by
    intro he;have h1 := p.single;rw [he,finrank_bot] at h1;omega)
  have he := eq_span_singleton_of_mem_of_finrank_eq_one p.single hF hFn
  obtain ⟨Q,hQ,rfl⟩ := Submodule.mem_map.mp hF
  have scaled (i : Fin 21) : ∃ c : K, ∀ T ∈ L d η, ∀ a,
      bracket η (d.toCoefficients.physicalContraction η i T) a =
        c * bracket η (Q T) a := by
    have hi : d.toCoefficients.physicalContraction η i ∈ allQ d η :=
      Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩
    have hh : w72Constrain (E d η) η (d.toCoefficients.physicalContraction η i)
        ∈ response d η := Submodule.mem_map_of_mem hi
    rw [he] at hh
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hh
    refine ⟨c,?_⟩
    intro T hT a
    apply bracket_shift
    have ht := DFunLike.congr_fun hc (⟨T,hT⟩ : L d η)
    change c • (K ∙ η).mkQ (Q T) =
      (K ∙ η).mkQ (d.toCoefficients.physicalContraction η i T) at ht
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,map_smul,ht,sub_self]
  intro i j T hT U hU a b
  obtain ⟨c,hc⟩ := scaled i
  obtain ⟨e,he⟩ := scaled j
  rw [hc T hT,hc U hU,he T hT,he U hU]
  ring

open MvPolynomial
noncomputable def bracketPoly (M : Box K) (a : PairIx) : MvPolynomial (Fin 3) K :=
  X a.1 * matrixVectorPolynomial M a.2 - X a.2 * matrixVectorPolynomial M a.1

theorem bracketPoly_eval (d : Full K) (i : Fin 21) (T : Box K) (x : Col K) (a : PairIx) :
    eval x (bracketPoly (d.V i * T * d.U i) a) =
      bracket x (d.toCoefficients.physicalContraction x i T) a := by
  simp only [bracketPoly,map_sub,map_mul,eval_X,matrixVectorPolynomial_eval,bracket,
    Coefficients.physicalContraction_apply,← mulVec_mulVec]

theorem tie_open (d : Full K) (S : Submodule K (Box K)) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → Tied d S x → ∀ y, Tied d S y := by
  by_cases h : ∀ y, Tied d S y
  · exact ⟨1,one_ne_zero,fun _ _ _ => h⟩
  unfold Tied Linked at h
  push Not at h
  obtain ⟨y,i,j,T,hT,U,hU,a,b,hne⟩ := h
  let f (l : Fin 21) (M : Box K) (c : PairIx) := bracketPoly (d.V l * M * d.U l) c
  let p := f i T a * f j U b - f i U b * f j T a
  have he (x) : eval x p = 0 ↔
      bracket x (d.toCoefficients.physicalContraction x i T) a *
        bracket x (d.toCoefficients.physicalContraction x j U) b =
      bracket x (d.toCoefficients.physicalContraction x i U) b *
        bracket x (d.toCoefficients.physicalContraction x j T) a := by
    simp only [p,f,map_sub,map_mul,bracketPoly_eval,sub_eq_zero]
  refine ⟨p,?_,fun x hx ht => False.elim (hx ((he x).mpr (ht i j T hT U hU a b)))⟩
  intro hz
  exact hne ((he y).mp (by rw [hz,map_zero]))

theorem general_open (d : Full K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → General d x := by
  choose p hp h using fun J : Set (Fin 21) => tie_open d (Submodule.span K (d.W '' J))
  obtain ⟨q,hq,he⟩ := polynomial_open_finset p hp
  exact ⟨q,hq,fun x hx J => h J x (he x hx J)⟩
end R21.W
