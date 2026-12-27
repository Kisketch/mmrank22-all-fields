import R21.GDAxes

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {ξ i j k t r : Fin 21}
variable {e : PhysicalAtom d.rotate.rotate} {l : ProfileCol K}

structure Coords (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (ξ i j : Fin 21) where
  k : Fin 21
  t : Fin 21
  r : Fin 21
  l : ProfileCol K
  s : ProfileCol K
  g : ProfileCol K
  hk : k ∈ c.support
  he : k ∈ e.support
  ht : t ∈ e.support
  hr : r ∈ e.support
  htk : t ≠ k
  hrk : r ≠ k
  hrt : r ≠ t
  hl : l ≠ 0
  hlk : l ⬝ᵥ (d.U k *ᵥ c.first) ≠ 0
  hlt : l ⬝ᵥ (d.U t *ᵥ c.first) ≠ 0
  hlr : l ⬝ᵥ (d.U r *ᵥ c.first) ≠ 0
  hs : ∃ a : K, a ≠ 0 ∧ s = a • c.last
  hsk : s ⬝ᵥ (d.U k *ᵥ c.first) = l ⬝ᵥ (d.U k *ᵥ c.first)
  hgk : g ⬝ᵥ (d.U k *ᵥ c.first) = 0
  hgt : g ⬝ᵥ (d.U t *ᵥ c.first) = l ⬝ᵥ (d.U t *ᵥ c.first)
  hgr : ∀ u, g ⬝ᵥ (d.U r *ᵥ u) = 0
  hξ : 2 ≤ (d.U ξ).rank
  hξc : ξ ∉ c.support
  hplane : (d.U ξ).mulVecLin.range = coordinateHyperplane l
  hlink : R21.Joint.Dense (LinkedAt d c e ξ i j t l)

theorem Column.common_zero (o : Column d c ξ i j η) (hk : k ∈ c.support) (he : k ∈ e.support) :
    o.a ⬝ᵥ (d.U k *ᵥ η) = 0 := by
  obtain ⟨v,hv⟩ := o.b.U_mem (common o.b c e hk he)
  change vecMulVec o.b.first v = d.U k at hv
  rw [← hv,vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,o.hab,smul_zero]

theorem coordinates [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hd : d ∈ orbit a) (c : PhysicalAtom d.rotate)
    (e : PhysicalAtom d.rotate.rotate)
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hne : i ≠ j)
    (hξ : 2 ≤ (d.U ξ).rank)
    (h : R21.Joint.Dense (fun η => OpenAt p η ∧ DoubleAt d c ξ i j η)) :
    Nonempty (Coords d c e ξ i j) := by
  have hξc : ξ ∉ c.support := by
    intro hmem
    apply (by omega : ¬ (d.U ξ).rank ≤ 1)
    apply pivot_on_anchor c e ξ hmem
    intro q hq
    obtain ⟨η,hη,hp,u,J,a',y,h',f,hI,h0,h1,h2,_⟩ := h q hq
    obtain ⟨hn,hg⟩ := hr.2.1 η hp
    exact ⟨η,hη,hn,(hg d hd).1.1.1,u,J,a',y,h',f,hI,h0,h1,by simpa using h2⟩
  obtain ⟨k,hk,he⟩ := adjacent c e
  obtain ⟨t,G,l,htk,hid,hh⟩ := dense_link hr hd hk he hi hj hne h
  obtain ⟨η,_,_,o,ht,hat,_,_,_,_,_,_,_,q,hq,hJl⟩ := hh 1 one_ne_zero
  have hak := o.common_zero hk he
  have hlk := (o.unit_action (c := c) he hak q hq hJl).1
  have hlt := (o.unit_action (c := c) ht ((o.from_normal _ _).mp hat) q hq hJl).1
  obtain ⟨r,hr',hrk,hrt,_⟩ := last_live o.hn o.core o.hf (thirdShift e o.u) o.a o.ha he
    ((o.from_normal _ _).mpr hak) hat
  change r ∈ e.support at hr'
  have hlr := last_weight hξ hid.1 hh hk he hr' hrk
  obtain ⟨n,hn,hnt⟩ := e_row c ht
  let s := (l ⬝ᵥ (d.U k *ᵥ c.first))/(c.last ⬝ᵥ (d.U k *ᵥ c.first))
  let g := (l ⬝ᵥ (d.U t *ᵥ c.first))/(n ⬝ᵥ (d.U t *ᵥ c.first))
  have hs := (support_read c k).mpr hk
  refine ⟨⟨k,t,r,l,s • c.last,g • n,hk,he,ht,hr',htk,hrk,hrt,hid.1,hlk,hlt,hlr,
    ⟨s,div_ne_zero hlk hs,rfl⟩,?_,?_,?_,?_,hξ,hξc,(link_plane hid.1 hξ hh).2.2.2,hh⟩⟩
  · rw [smul_dotProduct,smul_eq_mul];exact div_mul_cancel₀ _ hs
  · rw [smul_dotProduct,e_kill he ht htk.symm n hn,smul_zero]
  · rw [smul_dotProduct,smul_eq_mul];exact div_mul_cancel₀ _ hnt
  intro v
  rw [smul_dotProduct,e_kill hr' ht hrt n hn,smul_zero]

end R21.GD

