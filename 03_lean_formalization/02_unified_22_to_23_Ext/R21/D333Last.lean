import R21.D333Four
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

private theorem rank_options (S : Submodule K (Vec K))
    (h : ∀ a : Vec K, ¬ S ≤ K ∙ a) : finrank K S = 2 ∨ finrank K S = 3 := by
  have hb : S ≠ ⊥ := by
    intro he; apply h 0; rw [he]; exact bot_le
  have hn : finrank K S ≠ 0 := fun hh => hb (Submodule.finrank_eq_zero.mp hh)
  have h1 : finrank K S ≠ 1 := by
    intro hs
    obtain ⟨w,hw,hnw⟩ := S.ne_bot_iff.mp hb
    exact h w (eq_span_singleton_of_mem_of_finrank_eq_one hs hw hnw).le
  have ht := Submodule.finrank_le S
  change finrank K S ≤ finrank K (Fin 3 → K) at ht
  rw [Module.finrank_pi,Fintype.card_fin] at ht
  omega

theorem last_dimensions (len : Fintype.card I = 21)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) :
    let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
    let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
    let M := (p.projection e x y).range
    let A := M.map (LinearMap.fst K (Vec K) (Vec K))
    let B := M.map (LinearMap.snd K (Vec K) (Vec K))
    finrank K (X ⊓ Y : Submodule K (↥(p.darkᶜ) → K)) = 1 ∧
    finrank K (X ⊔ Y : Submodule K (↥(p.darkᶜ) → K)) = 3 ∧
    finrank K M = 3 ∧
    (finrank K A = 2 ∨ finrank K A = 3) ∧
    (finrank K B = 2 ∨ finrank K B = 3) := by
  intro X Y M A B
  have hd : p.dark.ncard = 3 := by rw [← p.count_dark,p.actual_three len]
  have allY : EveryY K I := actual_every_Y len
  obtain ⟨_,hc,_⟩ := p.remaining_four e len x y hx hy hX hY
  have hi : finrank K (X ⊓ Y : Submodule K (↥(p.darkᶜ) → K)) = 1 :=
    (p.pure_intersection e len allY x y hx hy hd hX hY).trans hc
  have hfree := p.projection_free e len allY x y hx hy hd hX hY
  refine ⟨hi,?_,p.projected_exact e len allY x y hx hy (Or.inr hd),rank_options A ?_,rank_options B ?_⟩
  · obtain ⟨hx2,hy2⟩ := p.active_pure_dims len x y hx hy
    have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
    change finrank K X = 2 at hx2
    change finrank K Y = 2 at hy2
    omega
  · exact fun a ha => (hfree a).1 (fun b hb => ha ⟨b,hb,rfl⟩)
  · exact fun a ha => (hfree a).2 (fun b hb => ha ⟨b,hb,rfl⟩)

#print axioms last_dimensions
end Kernel21.D0.Pair
