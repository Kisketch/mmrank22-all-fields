import R21.WFixed
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

open MvPolynomial
variable {J : Type*} [Fintype J]

theorem sidon [Infinite K] :
    ∃ u : J → K, Function.Injective u ∧
      ∀ i j k l, i ≠ j → k ≠ l → u i + u j = u k + u l → i = k ∨ i = l := by
  let A := {x : J × J // x.1 ≠ x.2}
  let B := {x : J × J × J × J //
    x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2}
  let f (a : A) : MvPolynomial J K := X a.val.1 - X a.val.2
  let g (b : B) : MvPolynomial J K :=
    X b.val.1 + X b.val.2.1 - (X b.val.2.2.1 + X b.val.2.2.2)
  have hf (a : A) : f a ≠ 0 := by
    intro h
    have he := congrArg (eval (Pi.single a.val.1 (1:K))) h
    simpa [f,Pi.single_apply,a.property.symm] using he
  have hg (b : B) : g b ≠ 0 := by
    intro h
    have he := congrArg (eval (Pi.single b.val.1 (1:K))) h
    simpa [g,Pi.single_apply,b.property.1.symm,b.property.2.1.symm,b.property.2.2.symm] using he
  obtain ⟨u,hu⟩ := exists_eval_all_ne_zero (Sum.elim f g)
    (by intro z;cases z with | inl a => exact hf a | inr b => exact hg b)
  refine ⟨u,?_⟩
  · constructor
    · intro i j he
      by_contra hn
      apply hu (.inl ⟨(i,j),hn⟩)
      simp [f,he]
    · intro i j k l hij _ he
      by_contra! hn
      apply hu (.inr ⟨(i,j,k,l),hij,hn⟩)
      simp [g,he]

theorem five_values [Infinite K] (hc : Fintype.card J = 5) :
    ∃ a b : J → K, ∀ x y : K, x ≠ 0 ∨ y ≠ 0 →
      4 ≤ (Set.range fun i => x * a i + y * b i).ncard := by
  obtain ⟨u,hu,hs⟩ := sidon (K := K) (J := J)
  refine ⟨u,fun i => u i ^ 2,?_⟩
  intro x y hn
  let f (i : J) := x * u i + y * u i ^ 2
  change 4 ≤ (Set.range f).ncard
  have hpair (i j : J) (h : i ≠ j) (he : f i = f j) :
      x + y * (u i + u j) = 0 := by
    apply (mul_eq_zero.mp (show (u i - u j) * (x + y * (u i + u j)) = 0 from
      calc _ = f i - f j := by unfold f;ring
           _ = 0 := sub_eq_zero.mpr he)).resolve_left
    exact sub_ne_zero.mpr (fun e => h (hu e))
  by_cases h : Function.Injective f
  · rw [Set.ncard_range_of_injective h,Nat.card_eq_fintype_card,hc];decide
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
    by_contra! hn'
    exact h (fun i j h => by by_contra hne;exact hn' i j hne h)
  have he' := hpair i j hij he
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,zero_mul,add_zero] at he'
    simp [hz,he'] at hn
  let U : Set J := {i}ᶜ
  have hU : U.ncard = 4 := by
    have hd := ({i} : Set J).ncard_add_ncard_compl
    rw [Set.ncard_singleton,Nat.card_eq_fintype_card,hc] at hd
    change 1 + U.ncard = 5 at hd
    omega
  have hi : Set.InjOn f U := by
    intro k hk l hl hkl
    by_contra hne
    have he'' := hpair k l hne hkl
    have hud := mul_left_cancel₀ hy (add_left_cancel (he'.trans he''.symm))
    exact (hs i j k l hij hne hud).elim (fun h => hk h.symm) (fun h => hl h.symm)
  let g : U → Set.range f := fun t => ⟨f t.val,t.val,rfl⟩
  have hg : Function.Injective g := fun a b he => Subtype.ext (hi a.property b.property (congrArg Subtype.val he))
  letI := (Set.finite_range f).fintype
  have hc' := Fintype.card_le_of_injective g hg
  rw [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,hU] at hc'
  exact hc' 

end R21.W
