import R21.D333Core
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem graph_of_match_five (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (h5 : finrank K (p.matching e x y) = 5) :
    ∃ B : Vec K ≃ₗ[K] Vec K, ∀ a ∈ (p.projection e x y).range, a.2 = B a.1 := by
  have heq : p.subE e y = p.subG e x := by
    rcases (p.subspace_dimensions e len allY x y hx hy hd hX hY).2.2.2.2 with
      ⟨h4, _⟩ | ⟨_, heq⟩
    · omega
    · exact heq
  let M := (p.projection e x y).range
  let left : M →ₗ[K] Vec K := (LinearMap.fst K (Vec K) (Vec K)).comp M.subtype
  let right : M →ₗ[K] Vec K := (LinearMap.snd K (Vec K) (Vec K)).comp M.subtype
  have hleft : Function.Surjective left := by
    intro u
    let w : p.spaceE e := ⟨p.readULin e.t u, Submodule.mem_sup_right ⟨u, rfl⟩⟩
    have hw : w.val * p.readV p.r y ∈ p.subE e y := ⟨w.val, w.property, rfl⟩
    rw [heq] at hw
    obtain ⟨z, hz, hm⟩ := hw
    have hm' : p.readU p.q x * z = w.val * p.readV p.r y := hm
    let t : p.matching e x y :=
      ⟨(w, ⟨z, hz⟩), sub_eq_zero.mpr hm'.symm⟩
    refine ⟨⟨p.projection e x y t, ⟨t, rfl⟩⟩, ?_⟩
    exact p.parameter_T e u
  have hright : Function.Surjective right := by
    intro v
    let z : p.spaceG e := ⟨p.readVLin e.τ v, Submodule.mem_sup_right ⟨v, rfl⟩⟩
    have hz : p.readU p.q x * z.val ∈ p.subG e x := ⟨z.val, z.property, rfl⟩
    rw [← heq] at hz
    obtain ⟨w, hw, hm⟩ := hz
    have hm' : w * p.readV p.r y = p.readU p.q x * z.val := hm
    let t : p.matching e x y :=
      ⟨(⟨w, hw⟩, z), sub_eq_zero.mpr hm'⟩
    refine ⟨⟨p.projection e x y t, ⟨t, rfl⟩⟩, ?_⟩
    exact p.parameter_N e v
  have hdim : finrank K M = finrank K (Vec K) := by
    change finrank K (p.projection e x y).range = finrank K (Fin 3 → K)
    rw [p.projected_exact e len allY x y hx hy (Or.inr hd),
      Module.finrank_pi, Fintype.card_fin]
  let leftEquiv : M ≃ₗ[K] Vec K :=
    LinearEquiv.ofBijective left
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := left)).mpr
        hleft, hleft⟩
  let rightEquiv : M ≃ₗ[K] Vec K :=
    LinearEquiv.ofBijective right
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := right)).mpr
        hright, hright⟩
  refine ⟨leftEquiv.symm.trans rightEquiv, ?_⟩
  intro a ha
  let b : M := ⟨a, ha⟩
  change rightEquiv b = rightEquiv (leftEquiv.symm (leftEquiv b))
  rw [LinearEquiv.symm_apply_apply]

#print axioms graph_of_match_five

end Kernel21.D0.Pair
