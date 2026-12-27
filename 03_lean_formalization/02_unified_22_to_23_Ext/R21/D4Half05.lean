import R21.D4MixedKill05
import R21.D4MixedGraph05b
import R21.D4MixedRead05
import R21.D4Union05b
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem left_full_exclusion05 (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (hLeft : finrank K ((LinearMap.fst K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 3)
    (hRight : finrank K ((LinearMap.snd K (Vec K) (Vec K)).comp
      (p.projection e x y).range.subtype).range = 2)
    (hsupport : ∀ w ∈ (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x)),
      w ≠ 0 → 4 ≤ {i | w i ≠ 0}.ncard)
    (hm : finrank K (p.matching e x y) = 4)
    (hx2 : finrank K ((p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))) = 2)
    (hy2 : finrank K ((p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))) = 2)
    (hv : finrank K ↥((p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x)) ⊔
      (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))) = 3) : False := by
  let P := p.left12 e x
  let Q := p.right12 e y
  let R := p.relations12 x y
  let D := P ⊓ Q
  let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
  let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
  obtain ⟨⟨B,hB⟩,hP,hyp⟩ := p.mixed_projection_graph_sup e len allY x y hx hy hd hX hY hLeft hRight
  obtain ⟨A,C,hAC,hA,hC,hdiag⟩ := p.mixed_representation05 e len allY x y hx hy hd hX hY B hB
  obtain ⟨hR,hp,hQ,hsub,hint⟩ := p.normalized_dimensions e len allY x y hx hy hd hX hY
  have hD : finrank K D = 4 := hint.trans hm
  have hPQ : P ⊔ Q = R := by
    apply Submodule.eq_of_le_of_finrank_eq hsub
    have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
    change finrank K P = 5 at hp
    change finrank K Q = 5 at hQ
    change finrank K ↥(P ⊓ Q) = 4 at hD
    change finrank K R = 6 at hR
    change finrank K ↥(P ⊔ Q) = finrank K R
    omega
  obtain ⟨hx1,hy1,_,hyq,h1,h2⟩ := p.pure12 e x y hx hy hd hX hY
  exact mixed_contradiction05 P Q D R X Y hD hQ hR hx2 hy2 hv hx1 hy1 hP hPQ
    inf_le_right hyp hyq h1 h2 (p.generate12 e x y hx hy hd hX hY)
    A C hAC hA hC hdiag hsupport
    (fun w hw z hz hn hn' hsep => p.joint_six e len x y hx hy hd hX hY w z hn hn' hsep hw hz)
    (le_inf hyp hyq)

#print axioms left_full_exclusion05
end Kernel21.D0.Pair
