import Mathlib.Tactic.Ring
import R21.OrdinaryLower
import R21.Quotient

set_option autoImplicit false
open Module Matrix
open scoped Classical
namespace R21.Outside

noncomputable def evalZ {K : Type*} [Field K] (Z : Vec K) : Vec K →ₗ[K] K where
  toFun f := f ⬝ᵥ Z
  map_add' f g := add_dotProduct _ _ _
  map_smul' c f := smul_dotProduct _ _ _

theorem evalZ_inj {K : Type*} [Field K] : Function.Injective (evalZ (K := K)) := by
  intro z z' he
  funext i
  have h := DFunLike.congr_fun he (Pi.single i (1 : K))
  change (Pi.single i 1) ⬝ᵥ z = (Pi.single i 1) ⬝ᵥ z' at h
  simpa [dotProduct, Pi.single_apply, ite_mul] using h

theorem compress_read {K : Type*} [Field K] (v : Basis (Fin 3) K (Vec K))
    (w : Fin 3 → Vec K →ₗ[K] K) (M : Mat K) :
    ∃ y : Vec K, ∀ (a : Vec K →ₗ[K] K) (Z : Vec K) (s : K),
      (∀ k, a (v k) • evalZ Z = (a (v k) * s) • w k) →
      a (M *ᵥ Z) = s * a y := by
  let F (j : Fin 3) : Vec K := fun i => M i j
  let b (j : Fin 3) : Vec K := Pi.single j 1
  let y (j : Fin 3) := ∑ k, (v.repr (F j) k * w k (b j)) • v k
  refine ⟨∑ j, y j, ?_⟩
  intro a Z s h
  have he : M *ᵥ Z = ∑ j, Z j • F j := by
    ext; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, F, mul_comm]
  rw [he, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  unfold y
  rw [map_sum, Finset.mul_sum]
  have hdecomp := congrArg a (v.sum_repr (F j))
  rw [map_sum] at hdecomp
  rw [← hdecomp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hz : evalZ Z (b j) = Z j := by
    change (Pi.single j 1) ⬝ᵥ Z = Z j
    simp [dotProduct, Pi.single_apply, ite_mul]
  have hk := DFunLike.congr_fun (h k) (b j)
  simp only [LinearMap.smul_apply, smul_eq_mul, hz] at hk
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ = v.repr (F j) k * (a (v k) * Z j) := by ring
    _ = _ := by rw [hk]; ring

theorem ordinary_upper {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (v : Basis (Fin 3) K (Vec K)) (w : Fin 3 → Vec K →ₗ[K] K)
    (a : I → Vec K →ₗ[K] K) (Z : I → Vec K) (s : I → K) (V : I → Mat K)
    (hcoord : ∀ i j, a i (V j *ᵥ Z i) = if j = i then 1 else 0)
    (hproj : ∀ i k, a i (v k) • evalZ (Z i) = (a i (v k) * s i) • w k) :
    Fintype.card I ≤ 3 ∧ Function.Surjective (fun y : Vec K => fun i => a i y) := by
  have hdelta (j : I) : ∃ y : Vec K, ∀ i, a i y = if j = i then 1 else 0 := by
    obtain ⟨y,hy⟩ := compress_read v w (V j)
    refine ⟨s j • y,fun i => ?_⟩
    have he (t : I) := (hy (a t) (Z t) (s t) (hproj t)).symm.trans (hcoord t j)
    have hs (t : I) : s t ≠ 0 := by
      obtain ⟨y',hy'⟩ := compress_read v w (V t)
      have hh := (hy' (a t) (Z t) (s t) (hproj t)).symm.trans (hcoord t t)
      intro h
      simp [h] at hh
    rw [map_smul, smul_eq_mul]
    by_cases hij : j = i
    · subst j; exact he i
    · have hz : s i * a i y = 0 := (he i).trans (ite_eq_right hij)
      rw [(mul_eq_zero.mp hz).resolve_left (hs i), mul_zero, ite_eq_right hij]
  choose u hu using hdelta
  let A : Vec K →ₗ[K] (I → K) := LinearMap.pi a
  have hs : Function.Surjective A := by
    intro f
    refine ⟨∑ j, f j • u j, ?_⟩
    funext i
    change a i (∑ j, f j • u j) = f i
    simp [map_sum, hu, mul_ite]
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  exact ⟨hle,hs⟩

theorem exact_ordinary_count {K : Type*} [Field K] (J : Finset (Fin 21)) (V : Terms K)
    (a : J → Vec K →ₗ[K] K)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f)
    (δ : Vec K →ₗ[K] K) (e : J)
    (v : Basis (Fin 3) K (Vec K)) (w : Fin 3 → Vec K →ₗ[K] K)
    (Z : ordinarySet a δ e → Vec K) (s : ordinarySet a δ e → K)
    (hcoord : ∀ (i j : ordinarySet a δ e),
      a i (V j.val *ᵥ Z i) = if j = i then 1 else 0)
    (hproj : ∀ (i : ordinarySet a δ e) k,
      a i (v k) • evalZ (Z i) = (a i (v k) * s i) • w k) :
    (ordinarySet a δ e).card = 3 ∧
    Function.Surjective (fun y : Vec K => fun i : ordinarySet a δ e => a i y) ∧
    ∃ y : Vec K, y ≠ 0 ∧ δ y = 0 ∧ a e y = 0 ∧
      (∀ j : ordinarySet a δ e, ∃ f : Vec K, V j.val = vecMulVec y f) ∧
      ∀ ⦃i j : ordinarySet a δ e⦄, i ≠ j → ∀ c : K, evalZ (Z i) ≠ c • evalZ (Z j) := by
  obtain ⟨hu,hs⟩ := ordinary_upper v w (fun i : ordinarySet a δ e => a i) Z s
    (fun i => V i.val) hcoord hproj
  rw [Fintype.card_coe] at hu
  obtain ⟨_,hl,y,hy,hδ,he,_,heq⟩ := ordinary_lower a (synth J V) hread δ e
  have hm (j : ordinarySet a δ e) : ∃ f : Vec K, V j.val = vecMulVec y f := by
    have hmem : V j.val ∈ (injectRow y).range := by
      rw [← heq hu]
      refine ⟨Pi.single j.val 1, ?_, synth_single J V j.val⟩
      intro t ht
      have hn : t ≠ j.val := fun h => ht (h.symm ▸ j.property)
      simp [hn]
    obtain ⟨f,hf⟩ := hmem
    exact ⟨f,hf.symm⟩
  refine ⟨le_antisymm hu hl,hs,y,hy,hδ,he,hm,?_⟩
  intro i j hij c h
  obtain ⟨f,hf⟩ := hm j
  have hmul (z : Vec K) : V j.val *ᵥ z = evalZ z f • y := by
    rw [hf]
    ext r
    change (∑ t, (y r * f t) * z t) = (∑ t, f t * z t) * y r
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  have hd := hcoord j j
  rw [hmul, map_smul, smul_eq_mul, ite_eq_left rfl] at hd
  have ho := hcoord i j
  rw [hmul, h, LinearMap.smul_apply, smul_eq_mul, map_smul, smul_eq_mul,
    ite_eq_right (Ne.symm hij)] at ho
  have hi := hcoord i i
  obtain ⟨fi,hfi⟩ := hm i
  have hei : V i.val *ᵥ Z i = evalZ (Z i) fi • y := by
    rw [hfi]
    ext r
    change (∑ t, (y r * fi t) * Z i t) = (∑ t, fi t * Z i t) * y r
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  rw [hei, map_smul, smul_eq_mul, ite_eq_left rfl] at hi
  have hc : c ≠ 0 := by
    intro hz
    simp [h,hz] at hi
  have h1 : evalZ (Z j) f ≠ 0 := by intro h0; simp [h0] at hd
  have h2 : a i y ≠ 0 := by intro h0; simp [h0] at hi
  exact mul_ne_zero (mul_ne_zero hc h1) h2 ho

#print axioms ordinary_upper
#print axioms exact_ordinary_count
end R21.Outside
