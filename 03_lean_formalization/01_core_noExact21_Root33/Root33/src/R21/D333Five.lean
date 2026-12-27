import R21.D333Abstract2
import R21.D333Graph
import R21.D333Diagonal
import R21.D333FourLevel
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem five_impossible (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y)
    (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3)
    (h5 : finrank K (p.matching e x y) = 5) : False := by
  let P := p.left12 e x
  let Q := p.right12 e y
  let R := p.relations12 x y
  let X := (p.readULin p.q).range.map (p.normalizeWord (p.readU p.q x))
  let Y := (p.readVLin p.r).range.map (p.normalizeWord (p.readV p.r y))
  haveI : Nonempty (↥(p.darkᶜ)) := Fintype.card_pos_iff.mp (by rw [p.twelve_active len hd]; decide)
  obtain ⟨hR,hP,hQ,hsub,hint⟩ := p.normalized_dimensions e len allY x y hx hy hd hX hY
  have hPQ : P = Q := by
    have he := hint.trans h5
    exact (Submodule.eq_of_le_of_finrank_eq (show P ⊓ Q ≤ P from inf_le_left)
      (he.trans hP.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq (show P ⊓ Q ≤ Q from inf_le_right) (he.trans hQ.symm))
  obtain ⟨hX2,hY2⟩ := p.active_pure_dims len x y hx hy
  have hpure : finrank K (p.projection e x y).ker = 2 := by
    rcases p.delta_three_dimensions e len allY x y hx hy hd with h|h
    · omega
    · exact h.2
  have hXY : X = Y := by
    have he := (p.pure_intersection e len allY x y hx hy hd hX hY).trans hpure
    exact (Submodule.eq_of_le_of_finrank_eq (show X ⊓ Y ≤ X from inf_le_left)
      (he.trans hX2.symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq (show X ⊓ Y ≤ Y from inf_le_right) (he.trans hY2.symm))
  obtain ⟨h1,_,hle,_,hmul,_⟩ := p.pure12 e x y hx hy hd hX hY
  let N := p.normalizeWord (p.readU p.q x)
  let g : p.spaceE e →ₗ[K] P :=
    (N.domRestrict (p.spaceE e)).codRestrict P (fun w => ⟨w.val,w.property,rfl⟩)
  have hsur : Function.Surjective g := by
    rintro ⟨w,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  have hdim : finrank K (p.spaceE e) = finrank K P := (p.rankE e len).trans hP.symm
  let G : p.spaceE e ≃ₗ[K] P := LinearEquiv.ofBijective g
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := g)).mpr hsur,hsur⟩
  let A := ((p.parameter e).comp (p.spaceE e).subtype).comp G.symm.toLinearMap
  have hnorm (w : P) : N (G.symm w).val = w.val :=
    congrArg Subtype.val (G.apply_symm_apply w)
  have hker (w : P) (hw : A w = 0) : w.val ∈ X := by
    obtain ⟨u,hu⟩ := p.expandE e (G.symm w).property
    change p.parameter e (G.symm w).val = 0 at hw
    rw [hw,show p.readU e.t 0 = 0 from map_zero (p.readULin e.t),add_zero] at hu
    exact ⟨_,⟨u,hu.symm⟩,hnorm w⟩
  obtain ⟨B,hB⟩ := p.graph_of_match_five e len allY x y hx hy hd hX hY h5
  refine five_abstract P R X hP hR hX2 (le_trans le_sup_left hsub) hle h1 ?_ ?_ ?_ A hker ?_
  rotate_left 3
  · intro u v w z he t
    refine p.product_identity e len allY x y hx hy hd hX hY B hB (G.symm u)
      (G.symm v) (G.symm w) (G.symm z) ?_ hPQ t
    change N _ * N _ = N _ * N _
    rw [hnorm,hnorm,hnorm,hnorm,he]
  · have h : R ⊔ P * Q = ⊤ := p.generate12 e x y hx hy hd hX hY
    rwa [← hPQ] at h
  · intro f hf w hw
    exact hmul f hf w (show w ∈ Q from hPQ ▸ hw)
  · intro w hw hn
    exact p.joint_five e len x y hx hy hd hX hY w hn hw (show w ∈ Y from hXY ▸ hw)

#print axioms five_impossible
end Kernel21.D0.Pair
