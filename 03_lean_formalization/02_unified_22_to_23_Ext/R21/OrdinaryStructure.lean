import R21.Limits
import R21.ShearBlock

set_option autoImplicit false
open Module Matrix R21.Split
open scoped Classical
namespace R21.Outside

private theorem positive_dim {K I : Type*} [Field K] [Fintype I]
    {S : Submodule K (I → K)} (h : S ≠ ⊥) : 0 < finrank K S := by
  have ht := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)
  exact (Nat.zero_le _).trans_lt ht

theorem ordinary_structure {K : Type*} [Field K] [Infinite K]
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x z y₀ : Vec K) (hz : x ⬝ᵥ z = 1)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0)
    (hon : ∀ j : J, form x (U j) y₀ ≠ 0) (hj : J.card = 14)
    (ht : finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2)
    (hplane : ∀ U' V' W' : Terms K, Exact21 U' V' W' →
      14 ≤ (Finset.univ.filter fun k => x ᵥ* U' k ≠ 0).card)
    (hnz : ∀ k, V k ≠ 0) :
    let B := synth J V
    let a := alpha J U x y₀
    let L := (readout J U W x y₀).comp (rows x).ker.subtype
    (∀ i, (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7) →
    (∀ i, finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) ≤ 1) →
    (∀ i, 0 < finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) →
      3 ≤ finrank K (B.comp (block a i)).range) →
    L.range = joint a B ∧
    ∃ (δ : Vec K →ₗ[K] K) (e : J), δ ≠ 0 ∧ δ y₀ = 0 ∧
      (∀ i k, B k = 0 → B (cut a δ.ker i k) = 0) ∧
      (∀ i k, k ∈ L.range → cut a δ.ker i k ∈ L.range) ∧
      (∃ k, B k = 0 ∧ cut a δ.ker e k ∉ L.range) ∧
      (∀ i, (¬ ∀ y ∈ δ.ker, a i y = a e y) →
        finrank K (B.comp (block a i)).range ≤ 2 ∧
        (∀ C : Mat K, x ᵥ* C = 0 → Matrix.trace (W i * C) = 0) ∧
        ∃ Z : Vec K, (∀ k, k i = a i ((B k) *ᵥ Z)) ∧
          (∀ j : J, a i ((V j) *ᵥ Z) = if j = i then 1 else 0)) := by
  intro B a L hcap hl hr
  have hbase : ∀ j, a j y₀ = 1 := fun j => inv_mul_cancel₀ (hon j)
  have hread : ∀ f : Vec K, ∃ k, ∀ y, B (Split.diag a y k) = vecMulVec y f := by
    intro f
    obtain ⟨C,rfl⟩ := rows_surj x z hz f
    exact ⟨_,exterior_identity U V W h J x y₀ hoff hon C⟩
  obtain ⟨_,_,hl4,hle,hd⟩ := exterior_dimensions U V W h J x z y₀ hz hoff hon hj ht
  change finrank K (joint a B) = 4 ∨ finrank K (joint a B) = 5 at hd
  have lim (i : J) := group_limits J V a i y₀ hbase hread hj L.range hle hl4
    (by change finrank K (joint a B) ≤ 5; omega) (hcap i) ((hl i).trans (by decide)) (hr i)
  have hdim (i : J) : finrank K ↥(joint a B ⊓ supportedOn (stableGroup a i)) ≤ 1 :=
    (lim i).2.2.2.1 (hl i)
  rcases physical_split U V W h J x z y₀ hz hoff hon hj ht with hs | ⟨heq,δ,e,hδ,hy,hp,hn,he,ho⟩
  · exfalso
    apply stable_joint_excluded a B (by rw [Fintype.card_coe, hj]) hs hdim
    rcases hd with hd | hd
    · left
      refine ⟨hd,fun i hi => ?_⟩
      exact ((lim i).2.2.2.2 hd (positive_dim hi)).1
    · right
      refine ⟨hd,fun i hi => ?_⟩
      rw [joint_block_eq_ker_block] at hi
      exact three_labels_of_nonzero_block U V W h J x y₀ hoff hon hj hplane hnz i hi
  · refine ⟨heq,δ,e,hδ,hy,hp,hn,he,fun i hi => ?_⟩
    apply physical_ordinary U V W h J x z y₀ hz hoff hon hj i
    · intro k hk
      exact heq.le ((ho i hi k hk).2)
    · exact (lim i).1
    · exact hcap i
    · intro k hk hne
      have hmem : cut a ⊤ i k ∈ L.range := (ho i hi k hk.1).2
      apply hr i
      apply positive_dim
      intro hbot
      have hv : cut a ⊤ i k ∈ L.range ⊓ supportedOn (stableGroup a i) := by
        refine ⟨hmem,?_⟩
        intro j hj'
        rw [stable_cut_apply,ite_eq_right hj']
      rw [hbot] at hv
      exact hne hv

#print axioms ordinary_structure
end R21.Outside
