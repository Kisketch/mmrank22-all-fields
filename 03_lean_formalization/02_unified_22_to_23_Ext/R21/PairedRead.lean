import R21.PhysicalLift
set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

noncomputable def weightedOutput {K : Type*} [Field K] (J : Finset (Fin 21))
    (V W : Terms K) (C : Mat K) (z : Vec K) : (J → K) →ₗ[K] Vec K where
  toFun k := (synth J V (fun j => Matrix.trace (W j * C) * k j)) *ᵥ z
  map_add' k l := by
    have he : (fun j : J => Matrix.trace (W j * C) * (k + l) j) =
        (fun j : J => Matrix.trace (W j * C) * k j) +
        (fun j : J => Matrix.trace (W j * C) * l j) := by ext; simp [mul_add]
    rw [he,map_add,Matrix.add_mulVec]
  map_smul' c k := by
    have he : (fun j : J => Matrix.trace (W j * C) * (c • k) j) =
        c • (fun j : J => Matrix.trace (W j * C) * k j) := by ext; simp [mul_left_comm]
    rw [he,map_smul,Matrix.smul_mulVec,RingHom.id_apply]

theorem paired_identity {K : Type*} [Field K] (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x y₀ : Vec K) (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (i : J) (C : Mat K) (z : Vec K) (hg : ∀ j ∉ J, V j *ᵥ z = 0)
    (hs : readout J U W x y₀ C ∈ supportedOn (stableGroup (alpha J U x y₀) i))
    (A : Mat K) :
    weightedOutput J V W C z (cut (alpha J U x y₀) ⊤ i
      (fun j => Matrix.trace (U j * A))) = A *ᵥ (C *ᵥ z) := by
  let a := alpha J U x y₀
  let p (j : Fin 21) := Matrix.trace (W j * C) * Matrix.trace (U j * A)
  let k (j : J) := Matrix.trace (U j * A)
  have he : (fun j : J => Matrix.trace (W j * C) * cut a ⊤ i k j) =
      fun j : J => p j := by
    funext j
    rw [stable_cut_apply]
    split
    · rfl
    · rename_i hj
      have hh : form x (U j) y₀ * Matrix.trace (W j * C) = 0 := hs j hj
      dsimp only [p]
      rw [(mul_eq_zero.mp hh).resolve_left (hon j),zero_mul,zero_mul]
  change synth J V (fun j => Matrix.trace (W j * C) * cut a ⊤ i k j) *ᵥ z = _
  rw [he,Matrix.mulVec_mulVec,h.cyclic.cyclic C A]
  change (∑ j : J, p j • V j) *ᵥ z = (∑ j, p j • V j) *ᵥ z
  have he' : ∑ j : J, p j • V j = ∑ j ∈ J, p j • V j :=
    Finset.sum_attach J (fun j => p j • V j)
  rw [he',Matrix.sum_mulVec,Matrix.sum_mulVec]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [Matrix.smul_mulVec,hg j hj,smul_zero]

theorem two_columns_spend_six {K : Type*} [Field K] (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (x y₀ : Vec K)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (i : J)
    (C D : Mat K) (z : Vec K) (hg : ∀ j ∉ J, V j *ᵥ z = 0)
    (hc : readout J U W x y₀ C ∈ supportedOn (stableGroup (alpha J U x y₀) i))
    (hd : readout J U W x y₀ D ∈ supportedOn (stableGroup (alpha J U x y₀) i))
    (hpair : ∀ y w : Vec K, ∃ A : Mat K, A *ᵥ (C *ᵥ z) = y ∧ A *ᵥ (D *ᵥ z) = w) :
    6 ≤ (stableGroup (alpha J U x y₀) i).card := by
  let a := alpha J U x y₀
  let S := supportedOn (K := K) (stableGroup a i)
  have he : finrank K S = (stableGroup a i).card := support_dim _
  rw [← he]
  apply pair_read_six ((weightedOutput J V W C z).domRestrict S)
    ((weightedOutput J V W D z).domRestrict S)
  intro y w
  obtain ⟨A,hA,hB⟩ := hpair y w
  let k (j : J) := Matrix.trace (U j * A)
  have hm : cut a ⊤ i k ∈ S := by
    intro j hj; rw [stable_cut_apply,ite_eq_right hj]
  exact ⟨⟨_,hm⟩,(paired_identity U V W h J x y₀ hon i C z hg hc A).trans hA,
    (paired_identity U V W h J x y₀ hon i D z hg hd A).trans hB⟩

#print axioms two_columns_spend_six
end R21.Outside
