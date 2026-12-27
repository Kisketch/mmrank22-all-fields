import R21.TPairMaps
set_option autoImplicit false
set_option maxHeartbeats 600000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat
open scoped Classical
namespace R21.Joint
variable {K : Type*} [Field K]

theorem low_pair_kernel {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (η x : ProfileCol K) (hn : η ≠ 0) (hx : x ≠ 0)
    (B C : V →ₗ[K] Mat K)
    (H : Submodule K (PairV K)) (hd : finrank K H ≤ 3)
    (hx1 : (x,0) ∈ H) (hx2 : (0,x) ∈ H)
    (hV : 4 ≤ finrank K V)
    (hb : ∀ w, B w *ᵥ η = 0) (hc : ∀ w, C w *ᵥ η = 0)
    (hh : ∀ w t, (B w *ᵥ t, C w *ᵥ t) ∈ H) :
    ∃ L : Submodule K V, 2 ≤ finrank K L ∧ ∀ w ∈ L,
      ∀ t, B w *ᵥ t ∈ Submodule.span K {x} ∧ C w *ᵥ t ∈ Submodule.span K {x} := by
  let p : PairV K := (x,0)
  let q : PairV K := (0,x)
  let R := Submodule.span K (Set.range ![p,q])
  have hR : R ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hx1
    · exact hx2
  have hi : LinearIndependent K ![p,q] := by
    rw [linearIndependent_fin2]
    refine ⟨fun e => hx (congrArg Prod.snd e),fun k e => ?_⟩
    have h : k • (0 : ProfileCol K) = x := congrArg Prod.fst e
    rw [smul_zero] at h
    exact hx h.symm
  have hr : finrank K R = 2 := by unfold R;rw [finrank_span_eq_card hi,Fintype.card_fin]
  let F := H.map R.mkQ
  have hF : finrank K F ≤ 1 := by
    have hl := finrank_map_mkQ_add R H
    rw [sup_eq_right.mpr hR,hr] at hl
    unfold F; omega
  let g : V →ₗ[K] (ProfileCol K →ₗ[K] PairV K) := {
    toFun w := (B w).mulVecLin.prod (C w).mulVecLin
    map_add' := by intros; apply LinearMap.ext; intro t; simp [add_mulVec]
    map_smul' := by intros; apply LinearMap.ext; intro t; simp [smul_mulVec] }
  let f : V →ₗ[K] (ProfileCol K →ₗ[K] (PairV K ⧸ R)) :=
    { toFun := fun w => R.mkQ.comp (g w)
      map_add' := by intros;ext;simp
      map_smul' := by intros;ext;simp }
  have hl (z : f.range) : z.val.range ≤ F := by
    obtain ⟨_,⟨w,rfl⟩⟩ := z
    rintro _ ⟨t,rfl⟩
    exact ⟨_,hh w t,rfl⟩
  have hk (z : f.range) : Submodule.span K {η} ≤ z.val.ker := by
    obtain ⟨_,⟨w,rfl⟩⟩ := z
    rw [Submodule.span_singleton_le_iff_mem]
    change R.mkQ (B w *ᵥ η, C w *ᵥ η) = 0
    rw [hb,hc]
    exact map_zero _
  have hL := finrank_le_annihilator_capacity (K := K) (V := ProfileCol K)
    (W := PairV K ⧸ R) (Z := ↥f.range) (Submodule.span K {η}) F f.range.subtype
    f.range.subtype_injective hl hk
  have h3 : finrank K (ProfileCol K) = 3 := by simp [ProfileCol]
  rw [h3,finrank_span_singleton hn] at hL
  have h2 : finrank K f.range ≤ 2 := hL.trans (Nat.mul_le_mul_left _ hF)
  have ht := f.finrank_range_add_finrank_ker
  refine ⟨f.ker,by omega,?_⟩
  intro w hw t
  have hm : (B w *ᵥ t,C w *ᵥ t) ∈ R :=
    (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun (show f w = 0 from hw) t)
  have he : Set.range ![p,q] = {p,q} := by ext z;simp [eq_comm,or_comm]
  unfold R at hm
  rw [he] at hm
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨Submodule.mem_span_singleton.mpr ⟨a,by simpa [p,q] using congrArg Prod.fst hab⟩,
    Submodule.mem_span_singleton.mpr ⟨b,by simpa [p,q] using congrArg Prod.snd hab⟩⟩

#print axioms low_pair_kernel
end R21.Joint
