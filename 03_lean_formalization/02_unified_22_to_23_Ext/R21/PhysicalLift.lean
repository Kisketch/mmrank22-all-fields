import R21.Lift
set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

theorem localized_difference {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (i : J) (C : Mat K)
    (hs : readout J U W x y₀ C ∈ supportedOn (stableGroup (alpha J U x y₀) i))
    (A : Mat K) :
    A * C - inside U V W J A C ∈
      ((synth J V).comp (block (alpha J U x y₀) i)).range := by
  let a := alpha J U x y₀
  let p (j : Fin 21) := Matrix.trace (W j * C) * Matrix.trace (U j * A)
  let k : J → K := fun j => p j.val
  have he : block a i k = k := by
    funext j
    change cut a ⊤ i k j = k j
    rw [stable_cut_apply]
    split
    · rfl
    · rename_i hj
      have hh : form x (U j) y₀ * Matrix.trace (W j * C) = 0 := hs j hj
      exact (show k j = 0 from by
        change Matrix.trace (W j * C) * _ = 0
        rw [(mul_eq_zero.mp hh).resolve_left (hon j),zero_mul]).symm
  refine ⟨k,?_⟩
  change synth J V (block a i k) = _
  rw [he,h.cyclic.cyclic C A]
  change (∑ j : J, p j • V j) = (∑ j, p j • V j) - ∑ j ∈ Jᶜ, p j • V j
  rw [← Finset.sum_add_sum_compl J,add_sub_cancel_right]
  exact Finset.sum_attach J (fun j => p j • V j)

noncomputable def evAt {K : Type*} [Field K] (z : Vec K) : Mat K →ₗ[K] Vec K where
  toFun M := M *ᵥ z
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

theorem localized_surjective {K : Type*} [Field K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (i : J) (C : Mat K)
    (hs : readout J U W x y₀ C ∈ supportedOn (stableGroup (alpha J U x y₀) i))
    (z : Vec K) (hg : ∀ j ∉ J, V j *ᵥ z = 0) (hne : C *ᵥ z ≠ 0) :
    Function.Surjective ((evAt z).domRestrict
      ((synth J V).comp (block (alpha J U x y₀) i)).range) := by
  intro y
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hne
  change (C *ᵥ z) r ≠ 0 at hr
  let u : Vec K := Pi.single r ((C *ᵥ z) r)⁻¹
  have hu : u ⬝ᵥ (C *ᵥ z) = 1 := by simp [u,dotProduct,Pi.single_apply,ite_mul,hr]
  let A := vecMulVec y u
  have ha : A *ᵥ (C *ᵥ z) = y := by
    ext j
    change (∑ k, (y j * u k) * (C *ᵥ z) k) = y j
    simp only [mul_assoc,← Finset.mul_sum]
    exact (congrArg (y j * ·) hu).trans (mul_one _)
  refine ⟨⟨_,localized_difference U V W h J x y₀ hon i C hs A⟩,?_⟩
  change (A * C - inside U V W J A C) *ᵥ z = y
  rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,ha]
  suffices inside U V W J A C *ᵥ z = 0 by rw [this,sub_zero]
  unfold inside
  rw [Matrix.sum_mulVec]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Matrix.smul_mulVec,hg j (Finset.mem_compl.mp hj),smul_zero]

#print axioms localized_difference
#print axioms localized_surjective
end R21.Outside
