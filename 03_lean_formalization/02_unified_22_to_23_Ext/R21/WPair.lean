import R21.WApply
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

noncomputable def sel (J : Set (Fin 21)) : Submodule K (Word K) where
  carrier := {w | ∀ j ∉ J, w j = 0}
  zero_mem' := by intro j hj; rfl
  add_mem' := by intro w u hw hu j hj;rw [Pi.add_apply,hw j hj,hu j hj,zero_add]
  smul_mem' := by intro a w hw j hj;rw [Pi.smul_apply,hw j hj,smul_zero]

theorem sel_le (J : Set (Fin 21)) : finrank K (sel (K := K) J) ≤ J.ncard := by
  let F : sel (K := K) J →ₗ[K] (J → K) := {
    toFun w j := w.val j.val
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  have hF : Function.Injective F := by
    intro a b he
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ J
    · exact congrFun he ⟨j,hj⟩
    · rw [a.property j hj,b.property j hj]
  have h := LinearMap.finrank_le_finrank_of_injective hF
  rwa [Module.finrank_pi,Set.fintypeCard_eq_ncard] at h

noncomputable def pair : f.S₁ →ₗ[K] Col K × Col K where
  toFun w := (f.row w.val,f.row (w.val * f.t))
  map_add' := by intros; simp [add_mul]
  map_smul' := by intros; simp [smul_mul_assoc]

noncomputable def pairV : sel (K := K) f.J →ₗ[K] (Fin 3 → Col K × Col K) where
  toFun v a := (readV d v.val a,readV d (v.val * f.t) a)
  map_add' := by intro a b;funext i;apply Prod.ext <;> simp [add_mul] <;> rfl
  map_smul' := by intro k a;funext i;apply Prod.ext <;> simp [smul_mul_assoc] <;> rfl

noncomputable def feed (w : f.S₁) : Col K →ₗ[K] sel (K := K) f.J where
  toFun y := ⟨w.val * f.x * f.r y,by
    intro j hj
    simp only [Pi.mul_apply,f.onS₁ w.val w.property j hj,zero_mul]⟩
  map_add' := by intro a b;apply Subtype.ext;simp [mul_add]
  map_smul' := by intro k a;apply Subtype.ext;simp [mul_smul_comm]

theorem read_feed (w : f.S₁) (y : Col K) (a : Fin 3) :
    f.pairV (f.feed w y) a = y a • f.pair w := by
  change (readV d (w.val * f.x * f.r y) a,readV d (w.val * f.x * f.r y * f.t) a) = _
  rw [show w.val * f.x * f.r y * f.t = w.val * f.t * f.x * f.r y by ring,
    f.moment_read _ (stay w.property),f.moment_read _ (shift w.property)]
  apply Prod.ext <;> funext b <;> rfl

theorem read_lower : 3 * finrank K f.pair.range ≤ finrank K f.pairV.range := by
  let g : (Fin 3 → f.pair.range) →ₗ[K] (Fin 3 → Col K × Col K) := {
    toFun v i := (v i).val
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }
  have hi : Function.Injective g := fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  have hl : g.range ≤ f.pairV.range := by
    rintro _ ⟨v,rfl⟩
    choose w hw using fun i => (v i).property
    refine ⟨∑ j, f.feed (w j) (Pi.single j 1),?_⟩
    funext i
    rw [map_sum,Finset.sum_apply]
    simp [read_feed,Pi.single_apply,hw,g]
  have ht := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_pi_fintype] at ht
  simpa using ht

theorem pair_budget : 3 * finrank K f.pair.range + finrank K f.pairV.ker ≤ f.J.ncard := by
  have hb := f.pairV.finrank_range_add_finrank_ker
  have hx := sel_le (K := K) f.J
  exact (Nat.add_le_add_right f.read_lower _).trans (hb.le.trans hx)

theorem pair_pos : 1 ≤ finrank K f.pair.ker := by
  have hh := f.pair.finrank_range_add_finrank_ker
  rw [f.gain] at hh
  have hc : f.J.ncard ≤ 3 * finrank K f.S + 2 := f.card
  have he := f.pair_budget.trans hc
  omega

end Frame
end R21.W
