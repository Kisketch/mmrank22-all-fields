import R21.D0NoLevel
import R21.D0Bilinear

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0
variable {K J : Type*} [Field K] [Fintype J]

theorem axis_parts (A : Submodule K (J → K)) (ha : finrank K A = 2)
    (s : Set J) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (h1 : coordinateProjection K s 1 ∈ A) (h2 : coordinateProjection K sᶜ 1 ∈ A)
    (w : J → K) (hw : w ∈ A) :
    coordinateProjection K s w ∈ K ∙ coordinateProjection K s 1 ∧
    coordinateProjection K sᶜ w ∈ K ∙ coordinateProjection K sᶜ 1 := by
  classical
  let z := coordinateProjection K s 1
  let t := coordinateProjection K sᶜ 1
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have hn : t ≠ 0 := by
    intro h
    have hh := congrFun h j
    simp [t, hj] at hh
  have hz : z ∉ K ∙ t := by
    intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have hh := congrFun hc i
    simp [t,z,hi] at hh
  have he : K ∙ z ⊔ K ∙ t = A := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
      exact ⟨h1,h2⟩
    · rw [line_sum _ hz, finrank_span_singleton hn, ha]
  rw [← he] at hw
  obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha'
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hb'
  have ho : coordinateProjection K s t = 0 := by
    ext i
    by_cases hi : i ∈ s <;> simp [t,hi]
  constructor
  · rw [map_add, map_smul, map_smul, ho, smul_zero, add_zero, show coordinateProjection K s z = z from cut_idem s 1]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  · rw [map_add, map_smul, map_smul, show coordinateProjection K sᶜ z = 0 from cut_off s 1,
      show coordinateProjection K sᶜ t = t from cut_idem sᶜ 1, smul_zero, zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem split_impossible (A P Q R : Submodule K (J → K))
    (ha : finrank K A = 2) (hp : finrank K P = 4) (hq : finrank K Q = 5)
    (hr : finrank K R = 6) (hAP : A ≤ P) (hPQ : P ≤ Q) (hQR : Q ≤ R)
    (hL : A * Q ≤ R) (hR : P * A ≤ R) (hgen : R ⊔ P * Q = ⊤)
    (s : Set J) (hs : 4 ≤ s.ncard) (ht : 4 ≤ sᶜ.ncard)
    (h1 : coordinateProjection K s 1 ∈ A) (h2 : coordinateProjection K sᶜ 1 ∈ A)
    (hst : ∀ w ∈ P, coordinateProjection K s w ∈ P)
    (hj : Fintype.card J = 11) : False := by
  classical
  have he := axis_parts A ha s (Set.nonempty_of_ncard_ne_zero (by omega))
    (Set.nonempty_of_ncard_ne_zero (by omega)) h1 h2
  obtain ⟨u,hu,hcu,hn⟩ := level_nonconstant P Q R s hp hr hs (hPQ.trans hQR) hQR hgen hst
  obtain ⟨v,hv,hcv,hm⟩ := level_nonconstant P Q R sᶜ hp hr ht (hPQ.trans hQR) hQR hgen
    (coordinateProjection_compl_stable _ _ hst)
  have hun : u ∉ A := by
    intro h
    exact hn (hcu ▸ (he u h).1)
  have hvn : v ∉ K ∙ u ⊔ A := by
    intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h0 : coordinateProjection K sᶜ u = 0 := by rw [← hcu, cut_off]
    have h' := congrArg (coordinateProjection K sᶜ) hxy
    rw [map_add, map_smul, h0, smul_zero, zero_add, hcv] at h'
    exact hm (h' ▸ (he y hy).2)
  have hz : u * v = 0 := by
    rw [← hcu, ← hcv]
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  have h := two_products A P Q R ha hp hq hr hAP hPQ hL hR u v hu hv hun hvn hz
  rw [hgen, finrank_top, Module.finrank_pi, hj] at h
  omega

namespace Pair
variable {I : Type*} [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem single_has_D4 [Infinite K] (len : Fintype.card I = 21) (allY : EveryY K I)
    (cap : WPlanes d) (hd : p.dark.ncard = 3) (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 4)
    (y : Vec K) (hy : p.sees y) :
    ∃ x, p.seesX x ∧ finrank K (p.matching e x y) = 4 := by
  classical
  by_contra! hn
  have h5 (x) (hx : p.seesX x) :
      finrank K (p.matching e x y) = 5 ∧ finrank K (p.projection e x y).ker = 2 :=
    (p.delta_three_dimensions e len allY x y hx hy hd).resolve_left (fun h => hn x hx h.1)
  obtain ⟨x, hx⟩ := p.seesX_exists
  obtain ⟨s,hs,ht,h1,h2,he⟩ := p.shared_indicator e len allY hd x y hx hy (fun u h => (h5 u h).2)
  have hj := p.joint_Y hd hX
  have hs' := p.level_minimum len y hy hj s hs (he ▸ h1)
  have ht' := p.level_minimum len y hy hj sᶜ ht (he ▸ h2)
  have hQ := p.Q_dim e len allY cap hd hY y hy
  have hsize := p.joint_size len hd hY
  have hR := p.K_dim e len allY cap hd hY x y hx hy
  have hRP := p.single_D5 e len allY cap hd hY hX x y hx hy (h5 x hx).1
  have hQR : p.Qspace e y ≤ p.Kspace x y := le_sup_right.trans (p.space_le e x y hx hy)
  refine split_impossible (p.axisX x) (p.Pspace e x) (p.Qspace e y) (p.Kspace x y)
    (p.axisX_rank len allY hd x hx) (p.P_dim e len allY cap hd hY x hx) (by omega)
    hR (p.axisX_le e x) hRP hQR (p.left_products e x y) ?_ (p.norm_all e x y hx hy)
    s hs' ht' h1 h2 ?_ ?_
  · rw [he]; exact p.right_products e x y
  · exact p.stable_P e len allY cap hd hX hY x y hx hy s hs ht (he ▸ h1) (he ▸ h2)
  · rw [Set.fintypeCard_eq_ncard]; omega

end Pair
end Kernel21.D0