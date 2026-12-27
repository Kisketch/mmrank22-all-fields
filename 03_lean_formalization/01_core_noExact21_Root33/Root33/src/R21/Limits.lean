import R21.Geometry
set_option autoImplicit false
open Module Matrix R21.Split
open scoped Classical
namespace R21.Outside

theorem support_dim {K I : Type*} [Field K] [Fintype I] (s : Finset I) :
    finrank K (supportedOn (K := K) s) = s.card := by
  let S := supportedOn (K := K) s
  let e : S ≃ₗ[K] (s → K) :=
    { toFun := fun x j => x.val j.val
      invFun := fun y => ⟨fun j => if h : j ∈ s then y ⟨j,h⟩ else 0, by
        intro j hj; simp [hj]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext j
        change (if h : j ∈ s then x.val j else 0) = x.val j
        by_cases hj : j ∈ s
        · simp [hj]
        · simp [hj, x.property j hj]
      right_inv := by
        intro y
        funext j
        change (if h : j.val ∈ s then y ⟨j.val,h⟩ else 0) = y j
        simp [j.property]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.finrank_eq.trans ((finrank_fintype_fun_eq_card K).trans (Fintype.card_coe s))

theorem block_defect {K I : Type*} [Field K] [Fintype I]
    (B : (I → K) →ₗ[K] Mat K) (a : I → Vec K →ₗ[K] K)
    (L : Submodule K (I → K)) (hL : L ≤ joint a B) (i : I) :
    let S := supportedOn (K := K) (stableGroup a i)
    let d := finrank K ↥(joint a B ⊓ S)
    let l := finrank K ↥(L ⊓ S)
    let r := finrank K (B.comp (block a i)).range
    d + r = (stableGroup a i).card ∧ l ≤ d ∧
    d + finrank K L ≤ l + finrank K (joint a B) := by
  intro S d l r
  have he : (block a i).range = S := by
    apply le_antisymm
    · rintro _ ⟨k,rfl⟩ j hj
      change cut a ⊤ i k j = 0
      rw [stable_cut_apply, ite_eq_right hj]
    · intro k hk
      refine ⟨k, ?_⟩
      funext j
      change cut a ⊤ i k j = k j
      rw [stable_cut_apply]
      split
      · rfl
      · rename_i hn; exact (hk j hn).symm
  have hd := (B.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at hd
  refine ⟨?_,Submodule.finrank_mono (inf_le_inf_right _ hL),?_⟩
  · unfold d r
    rw [LinearMap.range_comp,he,Nat.add_comm]
    have hj : joint a B ⊓ S = B.ker ⊓ S := joint_block_eq_ker_block a B i
    rw [hj, inf_comm B.ker S, hd]
    exact support_dim _
  · let D := joint a B ⊓ S
    have hs := Submodule.finrank_sup_add_finrank_inf_eq D L
    have h1 := Submodule.finrank_mono (show D ⊔ L ≤ joint a B from sup_le inf_le_left hL)
    have h2 := Submodule.finrank_mono (show D ⊓ L ≤ L ⊓ S from
      le_inf inf_le_right (inf_le_left.trans inf_le_right))
    change finrank K D + finrank K L ≤ finrank K ↥(L ⊓ S) + finrank K (joint a B)
    omega

theorem weak_group_rank {K : Type*} [Field K] [Infinite K]
    (J : Finset (Fin 21)) (V : Terms K) (a : J → Vec K →ₗ[K] K) (i : J)
    (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f)
    (hj : J.card = 14) :
    finrank K ((synth J V).comp (block a i)).range + 6 +
      finrank K (joint a (synth J V)) ≤ 14 := by
  obtain ⟨y,hy⟩ := separator a i y₀ hbase
  have hr := rank_filter (synth J V) a i y ((hy i).mpr rfl)
  rw [Fintype.card_coe,hj] at hr
  have hle := Submodule.finrank_mono ((outside_six J V a i hread).trans (away_span J V a i y hy))
  rw [contract_kernel (a i) y₀ (hbase i)] at hle
  omega

theorem group_limits {K : Type*} [Field K] [Infinite K]
    (J : Finset (Fin 21)) (V : Terms K) (a : J → Vec K →ₗ[K] K) (i : J)
    (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f)
    (hj : J.card = 14)
    (L : Submodule K (J → K)) (hL : L ≤ joint a (synth J V)) (hl4 : finrank K L = 4)
    (hdim : finrank K (joint a (synth J V)) ≤ 5)
    (hcap : (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7) :
    let N := joint a (synth J V)
    let S := supportedOn (K := K) (stableGroup a i)
    let d := finrank K ↥(N ⊓ S)
    let l := finrank K ↥(L ⊓ S)
    let r := finrank K ((synth J V).comp (block a i)).range
    l ≤ 2 → (0 < l → 3 ≤ r) →
    (stableGroup a i).card ≤ 6 ∧ r + finrank K N ≤ 7 ∧
      (0 < l → finrank K N = 4 ∧ r = 3 ∧ d = l) ∧
      (l ≤ 1 → d ≤ 1) ∧
      (finrank K N = 4 → 0 < d → 4 ≤ (stableGroup a i).card ∧ 3 ≤ r) := by
  intro N S d l r hl hpos
  obtain ⟨he,hle,hh⟩ := block_defect (synth J V) a L hL i
  have hw := weak_group_rank J V a i y₀ hbase hread hj
  have hlow := Submodule.finrank_mono hL
  change d + r = _ at he
  change l ≤ d at hle
  change d + finrank K L ≤ l + finrank K N at hh
  change r + 6 + finrank K N ≤ 14 at hw
  change finrank K L ≤ finrank K N at hlow
  change finrank K N ≤ 5 at hdim
  have hsize : (stableGroup a i).card ≤ 6 := by omega
  have hs := strict_group_rank J V a i y₀ hbase hread hj hsize hcap
  change r + 7 + finrank K N ≤ 14 at hs
  refine ⟨hsize,by omega,?_,?_,?_⟩
  · intro h; have := hpos h; omega
  · intro h
    by_cases hp : 0 < l
    · have := hpos hp; omega
    · omega
  · intro h hd
    have := hpos (by omega)
    omega

#print axioms block_defect
#print axioms group_limits
end R21.Outside
