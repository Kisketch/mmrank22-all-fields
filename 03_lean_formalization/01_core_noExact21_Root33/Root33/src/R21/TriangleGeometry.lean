import R21.Thin
import R21.MixedGeometry

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside.Stage

theorem thin_bounds {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K) (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (hx : c.x ≠ 0) (hJ : ∀ j, j ∈ J ↔ c.x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (hs : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hg : ∀ j ∉ J, V j *ᵥ c.z = 0) (hout : ∀ j : J, V j *ᵥ c.z ≠ 0)
    (ht01 : ThinAxis U V W J c 0 1) (ht10 : ThinAxis U V W J c 1 0)
    (hclear : ClearAxis U V W J c 0 1 ∨ ClearAxis U V W J c 1 0) : LocalBounds U V W J c.x := by
  apply physical_local_bounds hglobal U V W h J c.x hx hJ hseven _ (basis_tests c) hs
  intro y₀ hon a L i
  have hj : J.card = 14 := by
    rw [Finset.card_compl,Fintype.card_fin] at hseven
    omega
  have hoff : ∀ i ∉ J, c.x ᵥ* U i = 0 :=
    fun i hi => Classical.byContradiction fun hn => hi ((hJ i).mpr hn)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  change c.x p ≠ 0 at hp
  let z := (Pi.single p (c.x p)⁻¹ : Vec K)
  have hz : c.x ⬝ᵥ z = 1 := by simp [z,dotProduct,Pi.single_apply,mul_ite,hp]
  have ht := rank_of_two_tests U V W h J c.x y₀ hoff hon hj _ (basis_tests c) hs
  obtain ⟨_,_,hl4,hle,hd⟩ := exterior_dimensions U V W h J c.x z y₀ hz hoff hon hj ht
  have hbase : ∀ j, a j y₀ = 1 := fun j => inv_mul_cancel₀ (hon j)
  have hread : ∀ t : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y t := by
    intro t
    obtain ⟨C,rfl⟩ := rows_surj c.x z hz t
    exact ⟨_,exterior_identity U V W h J c.x y₀ hoff hon C⟩
  have ha : a i ≠ 0 := fun h0 =>
    zero_ne_one (show (0 : K) = 1 by simpa [h0] using hbase i)
  refine lifts_give_bounds J V a i y₀ hbase hread hj L.range hle hl4 ?_
    (card_contract hglobal U V W h J (a i) ha) ?_
  · change finrank K (joint a (synth J V)) = 4 ∨ finrank K (joint a (synth J V)) = 5 at hd
    omega
  · exact thin_lift_data U V W h J c y₀ hon i ht01 ht10 hclear hg hout hs

theorem clean_implies_clear {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (c : Chart K) (j l : Fin 2) (hne : j ≠ l)
    (R : Fin 3 → Mat K) (u : Fin 3 → Vec K →ₗ[K] K) (v : Fin 3 → Vec K)
    (h : CleanExpansion U V W J (c.e j) (c.e l) (c.s j) R u v) :
    ClearAxis U V W J c j l := by
  intro C y
  obtain ⟨A,ha,hb,hc⟩ := h y
  refine ⟨A,?_,?_⟩
  · intro b
    by_cases he : b = j
    · rw [he,ha,ite_eq_left rfl]
    · have h' : b = l := by omega
      rw [ite_eq_right he,h',hb]
  · rw [hc,Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.smul_mulVec,outer_at,c.right,ite_eq_right hne,zero_smul,smul_zero]

theorem triangular_chart {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K)
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21)) (c d : Chart K)
    (hx : c.x ≠ 0) (hz : c.z ≠ 0)
    (he : d.e = c.s) (hs : d.s = c.e) (hdx : d.x = c.z) (hdz : d.z = c.x)
    (hJ : ∀ j, j ∈ J ↔ c.x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (ht : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hg : ∀ j, j ∈ J ↔ V j *ᵥ c.z ≠ 0)
    (R S : Fin 3 → Mat K) (u u' : Fin 3 → Vec K →ₗ[K] K)
    (v v' : Basis (Fin 3) K (Vec K))
    (hd : ∀ k t, u k (v t) = if k = t then 1 else 0)
    (hd' : ∀ k t, u' k (v' t) = if k = t then 1 else 0)
    (hc : CleanExpansion U V W J (c.e 1) (c.e 0) (c.s 1) S u v)
    (hc' : CleanExpansion (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ)
      J (c.s 0) (c.s 1) (c.e 0) (fun k => (R k)ᵀ) u' v')
    (hthin : ThinAxis U V W J c 0 1)
    (hthin' : ThinAxis (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ) J d 1 0)
    (a : Fin 3 → Vec K →ₗ[K] K) (D : Fin 3 → Mat K) (f : Vec K →ₗ[K] K) (M : Mat K)
    (hfirst : ∀ y, ∃ A : Mat K, A *ᵥ c.e 0 = y ∧
      inside U V W J A (vecMulVec (c.e 0) (c.s 1)) =
        (∑ k, (a k y * GSix.test (R k) (c.e 0) (c.s 1)) • D k) + f y • M) : False := by
  have hcc := clean_implies_clear U V W J c 1 0 (by decide) S u v hc
  have hcr := clean_implies_clear (fun i => (V i)ᵀ) (fun i => (U i)ᵀ) (fun i => (W i)ᵀ)
    J d 0 1 (by decide) (fun k => (R k)ᵀ) u' v' (by rw [he,hs]; exact hc')
  have hb := thin_bounds hglobal U V W h J c hx hJ hseven ht
    (fun j hj => Classical.byContradiction fun h' => hj ((hg j).mpr h'))
    (fun j => (hg j).mp j.property) hthin (clear_thin _ _ _ _ _ _ _ hcc) (Or.inr hcc)
  have hb' := thin_bounds hglobal _ _ _ h.reflect J d (hdx.symm ▸ hz)
    (fun j => by rw [hdx,Matrix.vecMul_transpose]; exact hg j) hseven
    (fun b j => by rw [he,hs]; exact (GSix.test_transpose (W j) (c.e b) (c.s b)).trans (ht b j))
    (fun j hj => by rw [hdz,Matrix.mulVec_transpose]; exact Classical.byContradiction fun h' => hj ((hJ j).mpr h'))
    (fun j => by rw [hdz,Matrix.mulVec_transpose]; exact (hJ j).mp j.property)
    (clear_thin _ _ _ _ _ _ _ hcr) hthin' (Or.inl hcr)
  have hp := d.col_mem
  rw [he,hdx] at hp
  rw [hdx] at hb'
  exact triangular_excluded U V W h J c.x c.z (c.e 0) (c.e 1) (c.s 0) (c.s 1)
    (c.col_mem 0) (c.col_mem 1) (hp 0) (hp 1) R S u u' v v' hd hd' hb hb'
    hc hc' a D f M hfirst

#print axioms triangular_chart
end R21.Outside.Stage
