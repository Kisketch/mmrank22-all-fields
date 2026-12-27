import R21.ActualTwoAxisBudget
import R21.ActualTwoLabelSection
import Mathlib.Algebra.Module.Submodule.Union
import MMRank.RestrictedRankBudget
set_option autoImplicit false


namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- A finite family of actual read directions outside Kq admits one common
    full-reading f in q-perp over any infinite field. -/
theorem two_axis_exists_actual_full_read
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hq : q ≠ 0)
    (hdir : ∀ i ∈ J, ∀ c : K, alg.V i *ᵥ b ≠ c • q) :
    ∃ f : Fin 3 → K, q ⬝ᵥ f = 0 ∧
      ∀ i ∈ J, trace (alg.V i * vecMulVec b f) ≠ 0 := by
  classical
  let T := twoAxisRowSpace q
  let φ : J → Module.Dual K T := fun i => twoAxisRead alg b q i
  have hex : ∀ i : J, ∃ x : T, φ i x ≠ 0 := by
    intro i
    have hli : LinearIndependent K ![alg.V i *ᵥ b, q] := by
      rw [linearIndependent_fin2]
      refine ⟨hq, ?_⟩
      intro c hc
      exact hdir i i.property c hc.symm
    obtain ⟨f,g,hfw,hfq,hgw,hgq⟩ := two_independent_dual_rows (alg.V i *ᵥ b) q hli
    let f0 : T := ⟨f, by change q ⬝ᵥ f = 0; rwa [dotProduct_comm]⟩
    refine ⟨f0, ?_⟩
    change trace (alg.V i * vecMulVec b f) ≠ 0
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, hfw]
    exact one_ne_zero
  obtain ⟨f,hf⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists φ hex
  refine ⟨f.val, f.property, ?_⟩
  intro i hi
  exact hf ⟨i,hi⟩

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I]

/-- A seven-dimensional actual output span leaves at least four dimensions
    after quotienting by the three-dimensional physical b-output line space. -/
theorem two_axis_output_quotient_at_least_four
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b : Fin 3 → K) (J : Set I) (hb : b ≠ 0)
    (hW : 7 ≤ finrank K (Submodule.span K (alg.W '' J))) :
    4 ≤ finrank K (Submodule.span K (Set.range (fun i : J =>
      (fixedColumnSpace b).mkQ (alg.W i)))) := by
  classical
  let W := Submodule.span K (alg.W '' J)
  let C : Submodule K (Matrix (Fin 3) (Fin 3) K) := fixedColumnSpace b
  have hc : finrank K C = 3 := by
    rw [finrank_fixedColumnSpace hb]
    decide
  have hh := (C.mkQ.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← (Submodule.finrank_map_subtype_eq W (C.mkQ.ker.comap W.subtype)),
    Submodule.map_comap_subtype, Submodule.ker_mkQ] at hh
  have hker : finrank K (W ⊓ C : Submodule K (Matrix (Fin 3) (Fin 3) K)) ≤ 3 := by
    have hm := Submodule.finrank_mono (inf_le_right : W ⊓ C ≤ C)
    omega
  have hspan : W.map C.mkQ = Submodule.span K (Set.range (fun i : J => C.mkQ (alg.W i))) := by
    rw [Submodule.map_span]
    congr 1
    ext X
    simp [W]
  rw [hspan] at hh
  change finrank K (Submodule.span K (Set.range (fun i : J =>
      (fixedColumnSpace b).mkQ (alg.W i)))) + finrank K (W ⊓ C : Submodule K (Matrix (Fin 3) (Fin 3) K)) = finrank K W at hh
  change 7 ≤ finrank K W at hW
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- The real same-label full read and the output quotient bound are both
    derived before applying the actual first/external budget. -/
theorem two_axis_automatic_full_read_first_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hb : b ≠ 0) (hq : q ≠ 0)
    (hdir : ∀ i ∈ J, ∀ c : K, alg.V i *ᵥ b ≠ c • q)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0)
    (hW : 7 ≤ finrank K (Submodule.span K (alg.W '' J))) :
    ∃ f : Fin 3 → K, q ⬝ᵥ f = 0 ∧
      (∀ i ∈ J, trace (alg.V i * vecMulVec b f) ≠ 0) ∧
      matricesInto (S := Fin 3) (twoAxisRowSpace q) ≤ Submodule.span K (alg.U '' J) ∧
      6 ≤ finrank K (Submodule.span K (alg.U '' J)) ∧
      finrank K (Submodule.span K (alg.U '' J)) + 4 ≤ J.ncard := by
  obtain ⟨f,hf,hread⟩ := alg.two_axis_exists_actual_full_read b q J hq hdir
  have hqout := alg.two_axis_output_quotient_at_least_four b J hb hW
  have hreadout := alg.two_axis_full_read_output_quotient_lower b q f J hf hread
  have hbudget := alg.two_axis_actual_complete_budget b q J hb hsupp
  refine ⟨f,hf,hread,hbudget.1,hbudget.2.1,?_⟩
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- The actual evaluation of a first-factor matrix at q. -/
def twoAxisFirstEval (q : Fin 3 → K) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 3 → K) :=
  (LinearMap.applyₗ (R := K) (M := Fin 3 → K) (M₂ := Fin 3 → K) q).comp
    (Matrix.mulVecBilin K K)

/-- The same actual two-axis hypotheses also control the image of q. -/
theorem two_axis_automatic_first_q_image_budget
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hb : b ≠ 0) (hq : q ≠ 0)
    (hdir : ∀ i ∈ J, ∀ c : K, alg.V i *ᵥ b ≠ c • q)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0)
    (hW : 7 ≤ finrank K (Submodule.span K (alg.W '' J))) :
    finrank K ((Submodule.span K (alg.U '' J)).map (twoAxisFirstEval q)) + 10 ≤ J.ncard := by
  classical
  obtain ⟨f,hf,hread,hcontain,hfirst,hupper⟩ :=
    alg.two_axis_automatic_full_read_first_budget b q J hb hq hdir hsupp hW
  let E := Submodule.span K (alg.U '' J)
  let L := matricesInto (S := Fin 3) (twoAxisRowSpace q)
  have hLker : L ≤ (twoAxisFirstEval q).ker := by
    intro B hB
    obtain ⟨rows, rfl⟩ := hB
    change (rowsInclusion (twoAxisRowSpace q) rows) *ᵥ q = 0
    ext i
    change (rows i).val ⬝ᵥ q = 0
    rw [dotProduct_comm]
    exact (rows i).property
  have hLdim : 6 ≤ finrank K L := by
    rw [show L = matricesInto (S := Fin 3) (twoAxisRowSpace q) from rfl, finrank_matricesInto]
    let l : (Fin 3 → K) →ₗ[K] K := twoAxisDot q
    have hh := l.finrank_range_add_finrank_ker
    have hb' := Submodule.finrank_le l.range
    rw [Module.finrank_fintype_fun_eq_card] at hh
    simp only [Fintype.card_fin] at hh
    simp only [finrank_self] at hb'
    change 6 ≤ 3 * finrank K l.ker
    omega
  have hh := finrank_map_add_le_of_le_ker (twoAxisFirstEval q) E L hcontain hLker
  change finrank K E + 4 ≤ J.ncard at hupper
  change finrank K (E.map (twoAxisFirstEval q)) + 10 ≤ J.ncard
  omega

end MMRank.ExactAlgorithm

namespace MMRank.ExactAlgorithm
open Matrix Module
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

/-- The two actual small-support consequences, without separately assuming
    the same-label full read or the output quotient bound. -/
theorem two_axis_eleven_twelve_first_and_image_bounds
    (alg : ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (b q : Fin 3 → K) (J : Set I) (hb : b ≠ 0) (hq : q ≠ 0)
    (hdir : ∀ i ∈ J, ∀ c : K, alg.V i *ᵥ b ≠ c • q)
    (hsupp : ∀ f : Fin 3 → K, q ⬝ᵥ f = 0 → ∀ i ∉ J,
      trace (alg.V i * vecMulVec b f) = 0)
    (hW : 7 ≤ finrank K (Submodule.span K (alg.W '' J))) :
    (J.ncard ≤ 12 → finrank K (Submodule.span K (alg.U '' J)) ≤ 8 ∧
      finrank K ((Submodule.span K (alg.U '' J)).map (twoAxisFirstEval q)) ≤ 2) ∧
    (J.ncard ≤ 11 → finrank K (Submodule.span K (alg.U '' J)) ≤ 7 ∧
      finrank K ((Submodule.span K (alg.U '' J)).map (twoAxisFirstEval q)) ≤ 1) := by
  obtain ⟨f,hf,hread,hcontain,hfirst,hupper⟩ :=
    alg.two_axis_automatic_full_read_first_budget b q J hb hq hdir hsupp hW
  have hqimage := alg.two_axis_automatic_first_q_image_budget b q J hb hq hdir hsupp hW
  constructor <;> intro hcard <;> constructor <;> omega

end MMRank.ExactAlgorithm
