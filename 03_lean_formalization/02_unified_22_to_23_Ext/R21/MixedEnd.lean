import R21.MixedHits

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

def LocalBounds {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21))
    (x : Vec K) : Prop :=
  ∃ z y₀ : Vec K, x ⬝ᵥ z = 1 ∧
    (∀ i ∉ J, x ᵥ* U i = 0) ∧ (∀ j : J, form x (U j) y₀ ≠ 0) ∧ J.card = 14 ∧
    finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2 ∧
    (∀ U' V' W' : Terms K, Exact21 U' V' W' →
      14 ≤ (Finset.univ.filter fun k => x ᵥ* U' k ≠ 0).card) ∧
    (∀ k, V k ≠ 0) ∧
    let a := alpha J U x y₀
    let L := (readout J U W x y₀).comp (rows x).ker.subtype
    (∀ i, (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7) ∧
    (∀ i, finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) ≤ 1) ∧
    (∀ i, 0 < finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) →
      3 ≤ finrank K ((synth J V).comp (block a i)).range)

def AxisData {K : Type*} [Field K] (U V W : Terms K) (J : Finset (Fin 21))
    (e s : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K) : Prop :=
  ∃ (x : Vec K) (Vs : Mat K) (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K)
    (v : Fin 2 → Basis (Fin 3) K (Vec K)) (f : Fin 2 → Vec K →ₗ[K] K),
    LocalBounds U V W J x ∧ (∀ l, x ⬝ᵥ e l = 0) ∧
    (∀ j k t, u j k (v j t) = if k = t then 1 else 0) ∧ (∀ j, f j ≠ 0) ∧
    MixedExpansion U V W J e s R T Vs u (fun j k => v j k) f

theorem axis_hits {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (e s : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hd : AxisData U V W J e s R T) :
    2 ≤ (Finset.univ.filter fun k =>
      GSix.test (R 0 k) (e 0) (s 1) ≠ 0 ∧ GSix.test (R 0 k) (e 1) (s 0) = 0).card := by
  obtain ⟨x,Vs,u,v,f,hb,he,hdual,hf,hexp⟩ := hd
  obtain ⟨z,y₀,hz,hoff,hon,hj,ht,hplane,hnz,hcap,hl,hr⟩ := hb
  let a := alpha J U x y₀
  obtain ⟨_,δ,b,_,_,_,_,_,ho⟩ :=
    ordinary_structure U V W h J x z y₀ hz hoff hon hj ht hplane hnz hcap hl hr
  let O := ordinarySet a δ b
  have hprop (i : O) := ho i.val (Finset.mem_filter.mp i.property).2
  choose Z hZ using fun i : O => (hprop i).2.2
  let A : O → Vec K →ₗ[K] K := fun i => a i
  let g : O → K := fun i => probe (A i) (Z i) Vs
  have hread : ∀ f' : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f' := by
    intro f'
    obtain ⟨C,rfl⟩ := rows_surj x z hz f'
    exact ⟨_,exterior_identity U V W h J x y₀ hoff hon C⟩
  have hG8 (i : O) := mixed_read_scalar U V W h J i.val (A i) (Z i) x (hZ i).2
    (hprop i).2.1 e s he R T Vs u (fun j k => v j k) f hexp
  obtain ⟨j,w,hproj⟩ := project_mixed e s R T u v f g A Z hdual hG8
  have hc (i t : O) : a i (V t.val *ᵥ Z i) = if t = i then 1 else 0 := by
    have hh := (hZ i).2 t.val
    by_cases hti : t = i
    · subst t; simpa using hh
    · have hn : t.val ≠ i.val := fun h' => hti (Subtype.ext h')
      simpa [hti,hn] using hh
  obtain ⟨h3,_,_,_,_,_,_,hdir⟩ :=
    exact_ordinary_count J V a hread δ b (v j) w Z (fun i => s j ⬝ᵥ Z i) hc hproj
  have hA (i : O) : A i ≠ 0 := by
    have h1 : A i y₀ = 1 := inv_mul_cancel₀ (hon i)
    intro hz'; rw [hz'] at h1; exact zero_ne_one h1
  have hZne (i : O) : evalZ (Z i) ≠ 0 := by
    intro hzero
    have h0 : Z i = 0 := evalZ_inj (by
      rw [hzero]
      apply LinearMap.ext
      intro t
      change 0 = t ⬝ᵥ (0 : Vec K)
      rw [dotProduct_zero])
    have hh := hc i i
    simp [h0] at hh
  exact mixed_two_hits e s R T u v f g A Z hdual hG8
    (by rw [Fintype.card_coe]; exact h3.ge) hA hZne hdir hf

set_option maxHeartbeats 800000 in
theorem mixed_excluded {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (e s : Fin 2 → Vec K) (R : Fin 2 → Fin 3 → Mat K) (T : Mat K)
    (hd : AxisData U V W J e s R T)
    (hdR : AxisData (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ)
      J s e (fun j k => (R j k)ᵀ) Tᵀ) : False :=
  intersect_hits e s (R 0) (axis_hits U V W h J e s R T hd)
    (axis_hits (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) h.reflect J s e (fun j k => (R j k)ᵀ) Tᵀ hdR)

#print axioms axis_hits
#print axioms mixed_excluded
end R21.Outside
