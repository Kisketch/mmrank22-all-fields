import R21.WSurface
set_option autoImplicit false
set_option maxHeartbeats 260000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}
namespace Frame
variable (f : Frame d η)

def Stable : Prop := ∀ v : sel f.J, f.surface v = 0 → f.surface (f.move v) = 0
def Common (d : Full K) (η : Col K) (h : Col K) : Prop :=
  ∀ j ∈ G d η, ∀ T ∈ L d η, ∀ y, h ⬝ᵥ d.toCoefficients.physicalContraction y j T = 0

noncomputable def firstMap : sel (K := K) f.J →ₗ[K] (f.R →ₗ[K] Col K) where
  toFun v := (decode d η v.val).comp f.front
  map_add' := by intro a b;apply LinearMap.ext;intro z;simp
  map_smul' := by intro a b;apply LinearMap.ext;intro z;simp

theorem full_zero [IsAlgClosed K] (hb : Bounds d) (v : sel f.J)
    (h1 : f.firstMap v = 0) (h2 : f.firstMap (f.move v) = 0) : f.surface v = 0 := by
  apply LinearMap.ext
  intro T
  obtain ⟨⟨z,w⟩,rfl⟩ := (f.combine_bij hb).2 T
  change decode d η v.val (f.front z + f.back w) = 0
  rw [map_add,f.shift_read]
  exact show _ from (congrArg₂ (· + ·) (DFunLike.congr_fun h1 z) (DFunLike.congr_fun h2 w)).trans
    (zero_add _)

theorem common_of_line [IsAlgClosed K] (hb : Bounds d) (x : Col K)
    (hx : ∀ v : sel f.J, ∀ z, (f.firstMap v z) ⬝ᵥ x = 0) : Common (d := d) (η := η) x := by
  intro j hj T ht y
  have hj' : j ∈ f.J := by rw [f.total hb];exact hj
  let v : sel (K := K) f.J := ⟨Pi.single j 1,by
    intro i hi
    have he : i ≠ j := by intro e;exact hi (e.symm ▸ hj')
    simp [he]⟩
  have he : decode d η v.val = d.toCoefficients.physicalContraction η j := by
    simp [v,decode,Fintype.linearCombination_apply,Pi.single_apply]
  obtain ⟨a,ha⟩ := f.pureU.scale j hj y
  obtain ⟨⟨z,w⟩,hw⟩ := (f.combine_bij hb).2 ⟨T,ht⟩
  have hT : f.front z + f.back w = T := congrArg Subtype.val hw
  rw [ha,LinearMap.smul_apply,← he,← hT,map_add,f.shift_read,dotProduct_smul,dotProduct_add,
    dotProduct_comm x,dotProduct_comm x]
  change a • ((f.firstMap v z) ⬝ᵥ x + (f.firstMap (f.move v) w) ⬝ᵥ x) = 0
  rw [hx,hx,zero_add,smul_zero]

private theorem rank_step (k X A B : Type*) [Field k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (P : X →ₗ[k] A) (Q : X →ₗ[k] B) (hl : P.ker < Q.ker) (hz : Q.range ≠ ⊥)
    (n : ℕ) (hc : 15 + finrank k P.range ≤ n) (hu : n ≤ 17) :
    n = 17 ∧ finrank k Q.range = 1 := by
  have h1 := P.finrank_range_add_finrank_ker
  have h2 := Q.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_lt_finrank_of_lt hl
  have h4 : finrank k Q.range ≠ 0 := fun e => hz (Submodule.finrank_eq_zero.mp e)
  omega

private theorem kill_one (k X : Type*) [Field k] [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (F : X →ₗ[k] Col k) (hd : finrank k X = 2) : ∃ x : Col k, x ≠ 0 ∧ ∀ z, F z ⬝ᵥ x = 0 := by
  have hr := F.finrank_range_add_finrank_ker
  rw [hd] at hr
  have hne : coordinateOrthogonal F.range ≠ ⊥ := by
    intro h0
    have hh := finrank_coordinateOrthogonal F.range
    rw [h0,finrank_bot,Fintype.card_fin] at hh
    have h3 := Nat.le_of_sub_eq_zero hh.symm
    have h2 : finrank k F.range ≤ 2 := (Nat.le_add_right _ _).trans hr.le
    exact (show ¬ (3 : ℕ) ≤ 2 by decide) (h3.trans h2)
  obtain ⟨x,hx,hxn⟩ := (coordinateOrthogonal F.range).ne_bot_iff.mp hne
  exact ⟨x,hxn,fun z => hx _ ⟨z,rfl⟩⟩

theorem motion [IsAlgClosed K] (hb : Bounds d) (hs : ¬ f.Stable) :
    (G d η).ncard = 17 ∧ ∃ x : Col K, x ≠ 0 ∧ Common (d := d) (η := η) x := by
  unfold Stable at hs
  push Not at hs
  obtain ⟨v,hv,hn⟩ := hs
  have hl : f.surface.ker < f.firstMap.ker := by
    have hk : f.surface.ker ≤ f.firstMap.ker := by
      intro w hw
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      change f.surface w = 0 at hw
      change decode d η w.val (f.front z) = 0
      have hr := DFunLike.congr_fun hw (⟨f.front z,f.front_mem hb z⟩ : L d η)
      exact hr
    refine lt_of_le_not_ge hk ?_
    intro he
    have hm : f.firstMap (f.move v) = 0 := by
      apply LinearMap.ext
      intro z
      change decode d η (f.move v).val (f.front z) = 0
      rw [← f.shift_read]
      have hr := DFunLike.congr_fun hv (⟨f.back z,f.back_mem hb z⟩ : L d η)
      exact hr
    exact hn (he (show f.move v ∈ f.firstMap.ker from hm))
  have hz : f.firstMap.range ≠ ⊥ := by
    intro he
    have hh (a : sel f.J) : f.firstMap a = 0 := by
      have h0 := LinearMap.mem_range_self f.firstMap a
      rwa [he,Submodule.mem_bot] at h0
    exact hn (f.full_zero hb _ (hh _) (hh _))
  obtain ⟨h17,hd⟩ := rank_step K (sel (K := K) f.J) (L d η →ₗ[K] Col K) (f.R →ₗ[K] Col K)
    f.surface f.firstMap hl hz _ f.surface_budget (f.five.bound f.pureU)
  refine ⟨h17,?_⟩
  obtain ⟨F,hF,hFn⟩ := f.firstMap.range.ne_bot_iff.mp hz
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hd hF hFn
  obtain ⟨x,hxn,hx⟩ := kill_one K f.R F (f.dimR hb)
  refine ⟨x,hxn,f.common_of_line hb x ?_⟩
  intro a z
  have hm := LinearMap.mem_range_self f.firstMap a
  rw [he] at hm
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rw [← hc,LinearMap.smul_apply,smul_dotProduct]
  exact by rw [show F z ⬝ᵥ x = 0 from hx z,smul_zero]
end Frame
end R21.W
