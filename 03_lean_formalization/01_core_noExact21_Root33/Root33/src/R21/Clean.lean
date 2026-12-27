import R21.MixedEnd

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

def CleanExpansion {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (p q s : Vec K) (R : Fin 3 → Mat K)
    (u : Fin 3 → Vec K →ₗ[K] K) (v : Fin 3 → Vec K) : Prop :=
  ∀ y, ∃ A : Mat K, A *ᵥ p = y ∧ A *ᵥ q = 0 ∧
    ∀ C, inside U V W J A C =
      ∑ k : Fin 3, (u k y * Matrix.trace (R k * C)) • vecMulVec (v k) s

theorem clean_projection {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x p q s : Vec K) (hp : x ⬝ᵥ p = 0) (hq : x ⬝ᵥ q = 0)
    (R : Fin 3 → Mat K) (u : Fin 3 → Vec K →ₗ[K] K) (v : Basis (Fin 3) K (Vec K))
    (hd : ∀ k t, u k (v t) = if k = t then 1 else 0)
    (hexp : CleanExpansion U V W J p q s R u v)
    (i : J) (a : Vec K →ₗ[K] K) (Z : Vec K) (ha : a ≠ 0)
    (hcoord : ∀ j : J, a (V j *ᵥ Z) = if j = i then 1 else 0)
    (hw : ∀ C : Mat K, x ᵥ* C = 0 → Matrix.trace (W i * C) = 0) :
    (∀ k, a (v k) • evalZ Z = (a (v k) * (s ⬝ᵥ Z)) • colRead (R k) p) ∧
      s ⬝ᵥ Z ≠ 0 ∧ ∀ k, a (v k) ≠ 0 → ∀ t, GSix.test (R k) q t = 0 := by
  have he (k : Fin 3) (b t : Vec K) (hb : x ⬝ᵥ b = 0) (A : Mat K)
      (hg : ∀ C, inside U V W J A C =
        ∑ j : Fin 3, (u j (v k) * Matrix.trace (R j * C)) • vecMulVec (v j) s) :
      (t ⬝ᵥ Z) * a (A *ᵥ b) = GSix.test (R k) b t * ((s ⬝ᵥ Z) * a (v k)) := by
    rw [read_outer U V W h J i a Z x hcoord hw A b t hb,hg]
    simp [hd,ite_mul,ite_smul,probe_outer,GSix.test]
  have hproj (k : Fin 3) : a (v k) • evalZ Z = (a (v k) * (s ⬝ᵥ Z)) • colRead (R k) p := by
    obtain ⟨A,heq,_,hg⟩ := hexp (v k)
    apply LinearMap.ext
    intro t
    have hm := he k p t hp A hg
    rw [heq] at hm
    change a (v k) * (t ⬝ᵥ Z) = (a (v k) * (s ⬝ᵥ Z)) * GSix.test (R k) p t
    rw [mul_comm (a (v k)) (t ⬝ᵥ Z),hm]; ring
  have hs : s ⬝ᵥ Z ≠ 0 := by
    intro hzero
    have hk : ∃ k, a (v k) ≠ 0 := by
      by_contra! hh
      exact ha (v.ext fun k => hh k)
    obtain ⟨k,hk⟩ := hk
    have hz := hproj k
    rw [hzero,mul_zero,zero_smul] at hz
    have hZ : evalZ Z = 0 := (smul_eq_zero.mp hz).resolve_left hk
    have heq : Z = 0 := evalZ_inj (by
      rw [hZ]; apply LinearMap.ext; intro t
      change 0 = t ⬝ᵥ (0 : Vec K)
      rw [dotProduct_zero])
    have hh := hcoord i
    simp [heq] at hh
  refine ⟨hproj,hs,fun k hk t => ?_⟩
  obtain ⟨A,_,heq,hg⟩ := hexp (v k)
  have hm := he k q t hq A hg
  rw [heq,map_zero,mul_zero] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_right (mul_ne_zero hs hk)

theorem clean_structure {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x p q s : Vec K) (hp : x ⬝ᵥ p = 0) (hq : x ⬝ᵥ q = 0)
    (R : Fin 3 → Mat K) (u : Fin 3 → Vec K →ₗ[K] K) (v : Basis (Fin 3) K (Vec K))
    (hd : ∀ k t, u k (v t) = if k = t then 1 else 0)
    (hexp : CleanExpansion U V W J p q s R u v) (hb : LocalBounds U V W J x) :
    (∀ k t, GSix.test (R k) q t = 0) ∧
    ∃ (O : Finset J) (a : O → Vec K →ₗ[K] K) (Z : O → Vec K),
      O.card = 3 ∧ Function.Surjective (fun y : Vec K => fun i => a i y) ∧
      (∀ i, s ⬝ᵥ Z i ≠ 0) ∧
      (∀ i : O, ∀ j : J, a i (V j *ᵥ Z i) = if j = i.val then 1 else 0) ∧
      (∀ i : O, ∀ C : Mat K, x ᵥ* C = 0 → Matrix.trace (W i.val * C) = 0) := by
  obtain ⟨z,y₀,hz,hoff,hon,hj,ht,hplane,hnz,hcap,hl,hr⟩ := hb
  let a := alpha J U x y₀
  obtain ⟨_,δ,b,_,_,_,_,_,ho⟩ :=
    ordinary_structure U V W h J x z y₀ hz hoff hon hj ht hplane hnz hcap hl hr
  let O := ordinarySet a δ b
  have hprop (i : O) := ho i.val (Finset.mem_filter.mp i.property).2
  choose Z hZ using fun i : O => (hprop i).2.2
  let A : O → Vec K →ₗ[K] K := fun i => a i
  have hA (i : O) : A i ≠ 0 := by
    have h1 : A i y₀ = 1 := inv_mul_cancel₀ (hon i)
    intro hz'; rw [hz'] at h1; exact zero_ne_one h1
  have hh (i : O) := clean_projection U V W h J x p q s hp hq R u v hd hexp i.val
    (A i) (Z i) (hA i) (hZ i).2 (hprop i).2.1
  have hread : ∀ f' : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f' := by
    intro f'
    obtain ⟨C,rfl⟩ := rows_surj x z hz f'
    exact ⟨_,exterior_identity U V W h J x y₀ hoff hon C⟩
  have hc (i t : O) : a i (V t.val *ᵥ Z i) = if t = i then 1 else 0 := by
    have he := (hZ i).2 t.val
    by_cases hti : t = i
    · subst t; simpa using he
    · have hn : t.val ≠ i.val := fun h' => hti (Subtype.ext h')
      simpa [hti,hn] using he
  obtain ⟨h3,hs,_⟩ := exact_ordinary_count J V a hread δ b v (fun k => colRead (R k) p) Z
    (fun i => s ⬝ᵥ Z i) hc (fun i => (hh i).1)
  refine ⟨?_,O,A,Z,h3,hs,fun i => (hh i).2.1,fun i => (hZ i).2,fun i => (hprop i).2.1⟩
  let F : Vec K →ₗ[K] (O → K) := LinearMap.pi A
  have hi : Function.Injective F := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs
    rw [finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_coe,h3]
  intro k t
  have hactive : ∃ i, A i (v k) ≠ 0 := by
    by_contra! hzero
    apply v.ne_zero k
    apply hi
    rw [map_zero]
    exact funext hzero
  obtain ⟨i,hi'⟩ := hactive
  exact (hh i).2.2 k hi' t

#print axioms clean_structure
end R21.Outside
