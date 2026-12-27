import R21.D4Kill05
import R21.D4GraphRead05
import R21.D4Union05b
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem full_pair_excluded [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (hm : finrank K (p.matching e x y) = 4)
    (hLeft : finrank K ((LinearMap.fst K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 3)
    (hRight : finrank K ((LinearMap.snd K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 3) : False := by
  let P := p.left12 e x
  let Q := p.right12 e y
  let R := p.relations12 x y
  let D := P ⊓ Q
  let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
  let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
  haveI : Nonempty (↥(p.darkᶜ)) := Fintype.card_pos_iff.mp (by rw [p.twelve_active len hd]; decide)
  obtain ⟨⟨B,hB⟩,hP,hQ⟩ := p.full_projection_graph_sup e len allY x y hx hy hd hX hY hLeft hRight
  obtain ⟨hR,hp,hq,hsub,hint⟩ := p.normalized_dimensions e len allY x y hx hy hd hX hY
  have hD : finrank K D = 4 := hint.trans hm
  obtain ⟨hu,hv,hxp,hyq,h1,h2⟩ := p.pure12 e x y hx hy hd hX hY
  have hone : (1 : ↥(p.darkᶜ) → K) ∈ D := ⟨hxp hu,hyq hv⟩
  have hXle : finrank K X ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans (p.rankX len).le
  have hYle : finrank K Y ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans (p.rankY len).le
  have hdim (S : Submodule K (↥(p.darkᶜ) → K)) (hs : (1 : ↥(p.darkᶜ) → K) ∈ S) :
      1 ≤ finrank K S := by
    have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hs)
    rwa [finrank_span_singleton (one_ne_zero : (1 : ↥(p.darkᶜ) → K) ≠ 0)] at h
  change P = D ⊔ X at hP
  change Q = D ⊔ Y at hQ
  change finrank K P = 5 at hp
  change finrank K Q = 5 at hq
  have hdx := Submodule.finrank_sup_add_finrank_inf_eq D X
  have hdy := Submodule.finrank_sup_add_finrank_inf_eq D Y
  rw [← hP,hp,hD] at hdx
  rw [← hQ,hq,hD] at hdy
  have hdx1 := hdim (D ⊓ X) ⟨hone,hu⟩
  have hdy1 := hdim (D ⊓ Y) ⟨hone,hv⟩
  have hi : finrank K ↥(X ⊓ Y) = 1 := by
    have h0 := hdim (X ⊓ Y) ⟨hu,hv⟩
    have hle : X ⊓ Y ≤ D ⊓ X := le_inf
      (le_inf (inf_le_left.trans hxp) (inf_le_right.trans hyq)) inf_le_left
    have h := Submodule.finrank_mono hle
    omega
  have hs : D ⊔ (X ⊔ Y) = R := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have eq : P ⊔ Q = R := by
      apply Submodule.eq_of_le_of_finrank_eq hsub
      change finrank K ↥(P ⊓ Q) = 4 at hD
      change finrank K R = 6 at hR
      change finrank K ↥(P ⊔ Q) = finrank K R
      omega
    rw [← eq,hP,hQ]
    rw [sup_sup_sup_comm D X D Y,sup_idem]
  obtain ⟨A,hk,ha⟩ := p.graph_coordinate e len allY x y hx hy hd hX hY B hB
  have hmix : ∀ d ∈ D, ∀ v ∈ X ⊔ Y, d*v ∈ R := by
    intro w hw z hz
    obtain ⟨a,hax,b,hby,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add,mul_comm w a]
    exact R.add_mem (h1 a hax w hw.2) (h2 b hby w hw.1)
  have htop := total_square_of_sums P Q X Y D R hP hQ h1 h2
    (p.generate12 e x y hx hy hd hX hY)
  exact two_shift_contradiction D R X Y hD hR (by omega) (by omega) hi hu hv hone hs hmix htop
    (fun w hw z hz hn hn' hsep => p.joint_six e len x y hx hy hd hX hY w z hn hn' hsep hw hz)
    A hk ha

#print axioms full_pair_excluded
end Kernel21.D0.Pair
