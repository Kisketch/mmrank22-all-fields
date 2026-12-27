import R21.D4TailBase05

set_option autoImplicit false

open Matrix Module

namespace Kernel21.D0.FinalSpace

variable {K J : Type*} [Field K] [Fintype J]

private theorem extend_by_one05
    (A B : Submodule K (J → K)) {v : J → K}
    (hAB : A ≤ B) (hv : v ∈ B) (hv' : v ∉ A)
    (hr : 1 + finrank K A = finrank K B) : K ∙ v ⊔ A = B := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) hAB
  · rw [line_sum A hv', hr]

private theorem tail_left05 (C : FinalSpace K J) (y h t : J → K)
    (hy : y ∈ C.Y) (hy' : y ∉ C.X)
    (hh : h ∈ C.D) (hh' : h ∉ C.V)
    (ht : t ∈ C.P) (ht' : t ∉ C.D) :
    ∀ u ∈ C.P, ∃ a b c : K, ∃ z ∈ C.X, u = z + a • y + b • h + c • t := by
  have rankV : finrank K C.V = 3 := C.rv
  have rankD : finrank K C.D = 4 := C.hd
  have hV : K ∙ y ⊔ C.X = C.V :=
    extend_by_one05 _ _ le_sup_left (Submodule.mem_sup_right hy) hy' (by rw [C.rx, rankV])
  have hD : K ∙ h ⊔ C.V = C.D :=
    extend_by_one05 _ _ C.vp hh hh' (by rw [rankV, rankD])
  have hP : K ∙ t ⊔ C.D = C.P :=
    extend_by_one05 _ _ inf_le_left ht ht' (by rw [rankD, C.rp])
  intro u hu
  rw [← hP] at hu
  obtain ⟨c, w, hw, rfl⟩ := expand_one hu
  rw [← hD] at hw
  obtain ⟨b, v, hv, rfl⟩ := expand_one hw
  rw [← hV] at hv
  obtain ⟨a, z, hz, rfl⟩ := expand_one hv
  exact ⟨a, b, c, z, hz, by abel⟩

private theorem tail_right05 (C : FinalSpace K J) (x h n : J → K)
    (hx : x ∈ C.X) (hx' : x ∉ C.Y)
    (hh : h ∈ C.D) (hh' : h ∉ C.V)
    (hn : n ∈ C.Q) (hn' : n ∉ C.D) :
    ∀ v ∈ C.Q, ∃ a b c : K, ∃ z ∈ C.Y, v = z + a • x + b • h + c • n := by
  have hD : C.flip.D = C.D := inf_comm C.Q C.P
  have hV : C.flip.V = C.V := sup_comm C.Y C.X
  exact tail_left05 C.flip x h n hx hx' (hD.symm ▸ hh) (hV.symm ▸ hh') hn
    (hD.symm ▸ hn')

theorem tail_decomp05 (C : FinalSpace K J) (x y h t n : J → K)
    (hx : x ∈ C.X) (hx' : x ∉ C.Y) (hy : y ∈ C.Y) (hy' : y ∉ C.X)
    (hh : h ∈ C.D) (hh' : h ∉ C.V)
    (ht : t ∈ C.P) (ht' : t ∉ C.D) (hn : n ∈ C.Q) (hn' : n ∉ C.D) :
    ∀ w ∈ C.R, ∃ a b c d e f : K,
      w = a • (1 : J → K) + b • x + c • y + d • h + e • t + f • n := by
  have hnP : n ∉ C.P := fun hp => hn' ⟨hp, hn⟩
  have hR : K ∙ n ⊔ C.P = C.R :=
    extend_by_one05 _ _ C.pR (C.qR hn) hnP (by rw [C.rp, C.rr])
  have hxLine : x ∉ K ∙ (1 : J → K) :=
    fun hxM => hx' (((Submodule.span_singleton_le_iff_mem _ _).mpr C.hy) hxM)
  intro w hw
  rw [← hR] at hw
  obtain ⟨f, u, hu, rfl⟩ := expand_one hw
  obtain ⟨c, d, e, z, hz, rfl⟩ := tail_left05 C y h t hy hy' hh hh' ht ht' u hu
  obtain ⟨b, a, rfl⟩ := axis_decompose C.hx C.rx hx hxLine hz
  exact ⟨a, b, c, d, e, f, by abel⟩

theorem tail_dual05 (C : FinalSpace K J) (x y h t n : J → K)
    (hx : x ∈ C.X) (hx' : x ∉ C.Y) (hy : y ∈ C.Y) (hy' : y ∉ C.X)
    (hh : h ∈ C.D) (hh' : h ∉ C.V)
    (ht : t ∈ C.P) (ht' : t ∉ C.D) (hn : n ∈ C.Q) (hn' : n ∉ C.D) :
    let b : Fin 6 → J → K := ![y * n, h * h, h * n, x * t, h * t, t * n]
    ∃ L : Fin 6 → (J → K) →ₗ[K] K,
      (∀ i, ∀ w ∈ C.R, L i w = 0) ∧
        ∀ i j, L i (b j) = if i = j then 1 else 0 := by
  classical
  dsimp only
  apply six_dual05 C.R _ C.card C.rr
  exact six_span05 C.P C.Q C.X C.Y C.R x y h t n
    (C.xd.trans inf_le_left) (C.yd.trans inf_le_right)
    C.left C.right C.total
    (C.yd hy).1 hh.1 ht (C.xd hx).2 hh.2 hn
    (tail_left05 C y h t hy hy' hh hh' ht ht')
    (tail_right05 C x h n hx hx' hh hh' hn hn') hy hx

end Kernel21.D0.FinalSpace

#print axioms Kernel21.D0.FinalSpace.tail_decomp05
#print axioms Kernel21.D0.FinalSpace.tail_dual05
