import R21.CNoFull

set_option autoImplicit false
open Matrix Module MMRank
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {T : Submodule K (Mat K)}

theorem sym_rank (hd : finrank K T = 4)
    (L : T →ₗ[K] (Fin 3 → K)) (hs : ∀ X Y : T, X.val *ᵥ L Y = Y.val *ᵥ L X) :
    finrank K L.range ≤ 2 := by
  have hl := L.finrank_range_add_finrank_ker
  have hm := L.range.finrank_le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hm
  have hk : L.ker ≠ ⊥ := by intro h; rw [h,finrank_bot] at hl; omega
  obtain ⟨A,ha,ha0⟩ := L.ker.ne_bot_iff.mp hk
  have hh : L.range ≤ A.val.mulVecLin.ker := by
    rintro _ ⟨B,rfl⟩
    change A.val *ᵥ L B = 0
    rw [hs, show L A = 0 from ha, Matrix.mulVec_zero]
  have ha' : A.val.mulVecLin.ker ≠ ⊤ := by
    intro he
    apply ha0
    have h0 := LinearMap.ker_eq_top.mp he
    apply Subtype.ext
    ext i j
    have hx := congrArg (fun f : (Fin 3 → K) →ₗ[K] (Fin 3 → K) => f (Pi.single j 1) i) h0
    simpa [Matrix.mulVecLin_apply] using hx
  have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ha')
  rw [finrank_top, Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
  have hle := Submodule.finrank_mono hh
  omega

theorem sym_kernel (hd : finrank K T = 4)
    (hev : ∀ v : Fin 3 → K, v ≠ 0 → 2 ≤ finrank K (evalOn T v).range)
    (L : T →ₗ[K] (Fin 3 → K)) (hs : ∀ X Y : T, X.val *ᵥ L Y = Y.val *ᵥ L X)
    (y : L.range) (hy : y ≠ 0) : L.ker = (evalOn T y.val).ker ∧ finrank K L.range = 2 := by
  have hl := L.finrank_range_add_finrank_ker
  have hu := sym_rank hd L hs
  have hv := hev y.val (fun hz => hy (Subtype.ext hz))
  have he := (evalOn T y.val).finrank_range_add_finrank_ker
  have hi : L.ker ≤ (evalOn T y.val).ker := by
    intro X hX
    obtain ⟨Y,hY⟩ := y.property
    change X.val *ᵥ y.val = 0
    rw [← hY,hs,show L X = 0 from hX, Matrix.mulVec_zero]
  have hi' := Submodule.finrank_mono hi
  exact ⟨Submodule.eq_of_le_of_finrank_eq hi (by omega), by omega⟩

def planePair (F H : Submodule K (Fin 3 → K)) (S : Submodule K T)
    (h : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F) : S →ₗ[K] (H →ₗ[K] F) where
  toFun x := (x.val.val.mulVecLin.domRestrict H).codRestrict F
    (fun y => h _ x.val.property y.val)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact Matrix.add_mulVec x.val.val y.val.val z.val
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact Matrix.smul_mulVec c x.val.val z.val

theorem pair_nz (F H : Submodule K (Fin 3 → K)) (S : Submodule K T)
    (h : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F)
    (hz : ∀ y : H, y ≠ 0 → Disjoint (evalOn T y.val).ker S)
    (x : S) (y : H) (he : planePair F H S h x y = 0) : x = 0 ∨ y = 0 := by
  by_cases hy : y = 0
  · exact Or.inr hy
  left
  have hm : x.val ∈ (evalOn T y.val).ker := congrArg Subtype.val he
  exact Subtype.ext (Submodule.disjoint_def.mp (hz y hy) x.val hm x.property)

theorem no_bilin_two [IsAlgClosed K] {A B C : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (g : A →ₗ[K] (B →ₗ[K] C))
    (ha : finrank K A = 2) (hb : finrank K B = 2) (hc : finrank K C = 2)
    (hz : ∀ x y, g x y = 0 → x = 0 ∨ y = 0) : False := by
  let : Nontrivial A := Module.nontrivial_of_finrank_pos (by rw [ha]; decide : 0 < finrank K A)
  have hu := finrank_right_le_one_of_nonsingular_bilinear (ha.trans hc.symm) g hz
  rw [hb] at hu
  omega

theorem no_bilin_sub [IsAlgClosed K] {M N : Type*}
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    {A : Submodule K M} (S : Submodule K A) (H F : Submodule K N)
    (g : S →ₗ[K] (H →ₗ[K] F))
    (ha : finrank K S = 2) (hb : finrank K H = 2) (hc : finrank K F = 2)
    (hz : ∀ x y, g x y = 0 → x = 0 ∨ y = 0) : False :=
  no_bilin_two (K := K) (A := S) (B := H) (C := F) g ha hb hc hz

theorem no_plane_pair [IsAlgClosed K] (F H : Submodule K (Fin 3 → K)) (S : Submodule K T)
    (h : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F)
    (hf : finrank K F = 2) (hr : finrank K H = 2) (hd : finrank K S = 2)
    (hz : ∀ y : H, y ≠ 0 → Disjoint (evalOn T y.val).ker S) : False :=
  no_bilin_sub S H F (planePair F H S h) hd hr hf (pair_nz F H S h hz)

theorem sym_compl {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (L : V →ₗ[K] (Fin 3 → K)) (hv : finrank K V = 4) (hr : finrank K L.range = 2) :
    ∃ S : Submodule K V, finrank K S = 2 ∧ Disjoint L.ker S := by
  obtain ⟨S,hS⟩ := L.ker.exists_isCompl
  have hsum := Submodule.finrank_add_eq_of_isCompl hS
  have hl := L.finrank_range_add_finrank_ker
  exact ⟨S,by omega,hS.disjoint⟩

theorem plane_sym_zero [IsAlgClosed K] (hd : finrank K T = 4)
    (F : Submodule K (Fin 3 → K)) (hf : finrank K F = 2)
    (hcol : ∀ X ∈ T, ∀ v, X *ᵥ v ∈ F)
    (hev : ∀ v : Fin 3 → K, v ≠ 0 → 2 ≤ finrank K (evalOn T v).range)
    (L : T →ₗ[K] (Fin 3 → K))
    (hs : ∀ X Y : T, X.val *ᵥ L Y = Y.val *ᵥ L X) : L = 0 := by
  by_contra hn
  have hne : L.range ≠ ⊥ := fun h => hn (LinearMap.range_eq_bot.mp h)
  obtain ⟨v,hv,hv0⟩ := L.range.ne_bot_iff.mp hne
  have hr := (sym_kernel hd hev L hs ⟨v,hv⟩ (fun he => hv0 (congrArg Subtype.val he))).2
  obtain ⟨S,hdim,hS⟩ := sym_compl L hd hr
  apply no_plane_pair F L.range S hcol hf hr hdim
  intro y hy
  rw [← (sym_kernel hd hev L hs y hy).1]
  exact hS

end R21
