import R21.LocalProfile

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside

def OffDiagonal {K E : Type*} [Field K] [AddCommGroup E] [Module K E] : Prop :=
  (∃ T : E →ₗ[K] Vec K, Function.Surjective T) ∨
  ∃ (D₁ D₂ : E →ₗ[K] Vec K) (r₁ r₂ : Vec K) (m : K) (f g : Vec K →ₗ[K] K),
    g ≠ 0 ∧
    (∀ y : Vec K, ∃ x : E, y = D₂ x + (m * f y) • r₂) ∧
    (∀ y : Vec K, ∃ x : E, D₁ x = (m * g y) • r₁) ∧
    (∀ y : Vec K, ∃ (x : E) (t : K), y = D₁ x + t • r₁)

theorem off_rank {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (h : OffDiagonal (K := K) (E := E)) : 3 ≤ finrank K E := by
  rcases h with ⟨T,hT⟩ | ⟨D₁,D₂,r₁,r₂,m,f,g,hg,ha,hb,hc⟩
  · have ht := LinearMap.finrank_le_finrank_of_surjective hT
    rwa [finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
  · exact saturated_error D₁ D₂ r₁ r₂ m f g hg ha hb hc

def LiftData {K D E : Type*} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup E] [Module K E] (n : ℕ) : Prop :=
  ∃ (z o : D →ₗ[K] (K × K)) (ev : E →ₗ[K] Vec K), ev ≠ 0 ∧
    (∀ d, z d ≠ 0 → Function.Surjective ev) ∧
    (∀ d, d ≠ 0 → z d = 0 →
      o d ≠ 0 ∧ ∃ (T : ev.ker →ₗ[K] Vec K) (r : Vec K),
        ∀ y : Vec K, ∃ (x : ev.ker) (t : K), y = T x + t • r) ∧
    (Function.Surjective z → ∃ r s : (Fin n → K) →ₗ[K] Vec K,
      ∀ y w, ∃ c, r c = y ∧ s c = w) ∧
    (z = 0 → Function.Surjective o → OffDiagonal (K := K) (E := ev.ker))

theorem sharp_lift {K D E : Type*} [Field K] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (n : ℕ) (hd : finrank K E ≤ 4) (hdata : LiftData (K := K) (D := D) (E := E) n)
    (hbound : finrank K D ≤ 2 → (0 < finrank K D → 3 ≤ finrank K E) →
      0 < finrank K D → finrank K E = 3 ∧ n = 3 + finrank K D) :
    finrank K D ≤ 1 ∧ (0 < finrank K D → 3 ≤ finrank K E) := by
  obtain ⟨z,o,ev,hev,hon,hoff,hz,ho⟩ := hdata
  obtain ⟨hl,hr,hcase⟩ := localized_profile z o ev hev hd hon hoff
  refine ⟨?_,hr⟩
  by_contra! hgt
  obtain ⟨he,hn⟩ := hbound hl hr (by omega)
  have hdim : finrank K D = finrank K (K × K) := by
    rw [finrank_prod,finrank_self]; omega
  rcases hcase with ⟨h0,hi⟩ | ⟨_,hi⟩
  · have hker := off_rank (ho h0 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi))
    have hp : ev.range ≠ ⊥ := fun h => hev (LinearMap.range_eq_bot.mp h)
    have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hp)
    have heq := ev.finrank_range_add_finrank_ker
    omega
  · obtain ⟨r,s,hh⟩ := hz ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi)
    have h6 := pair_read_six r s hh
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h6
    omega

theorem lifts_give_bounds {K : Type*} [Field K] [Infinite K]
    (J : Finset (Fin 21)) (V : Terms K) (a : J → Vec K →ₗ[K] K) (i : J)
    (y₀ : Vec K) (hbase : ∀ j, a j y₀ = 1)
    (hread : ∀ f : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y f)
    (hj : J.card = 14)
    (L : Submodule K (J → K)) (hL : L ≤ joint a (synth J V)) (hl4 : finrank K L = 4)
    (hdim : finrank K (joint a (synth J V)) ≤ 5)
    (hcap : (Finset.univ.filter fun j : J => contract (a i) (V j) = 0).card ≤ 7) :
    let D := L ⊓ supportedOn (stableGroup a i)
    let E := ((synth J V).comp (block a i)).range
    LiftData (K := K) (D := D) (E := E) (stableGroup a i).card →
    finrank K D ≤ 1 ∧ (0 < finrank K D → 3 ≤ finrank K E) := by
  intro D E hdata
  have hlow := Submodule.finrank_mono hL
  have hw := weak_group_rank J V a i y₀ hbase hread hj
  change finrank K E + 6 + _ ≤ 14 at hw
  refine sharp_lift _ (by omega) hdata ?_
  intro hl hr hpos
  have hlim := group_limits J V a i y₀ hbase hread hj L hL hl4 hdim hcap hl hr
  obtain ⟨_,hr3,he⟩ := hlim.2.2.1 hpos
  have hcard := (block_defect (synth J V) a L hL i).1
  rw [hr3,he,Nat.add_comm] at hcard
  exact ⟨hr3,hcard.symm⟩

#print axioms sharp_lift
#print axioms lifts_give_bounds
end R21.Outside
