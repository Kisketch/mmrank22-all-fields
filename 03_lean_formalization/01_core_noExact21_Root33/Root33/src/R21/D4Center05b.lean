import R21.D4Reads05
import R21.D0Graph
import R21.D0Planes

set_option autoImplicit false

open Matrix Module MMRank

namespace Kernel21.D0.FinalSpace.Reads

variable {K J : Type*} [Field K] [Fintype J] {C : FinalSpace K J}
  {x y h t n : J → K} (F : Reads C x y h t n)

include F in
theorem center_five05 (s : Set J) (c : J → K) (hc : c ∈ C.V)
    (hn : c ≠ 0) (hs : ∀ i ∉ s, c i = 0) (hh : ∀ i ∉ s, h i = 0) :
    5 ≤ s.ncard := by
  classical
  let W := coordinateSection K (⊤ : Submodule K (J → K)) s
  let index : Fin 3 → Fin 6 := ![1, 2, 4]
  have index_injective : Function.Injective index := by
    change Function.Injective (![1, 2, 4] : Fin 3 → Fin 6)
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let products : Fin 6 → J → K := ![y*n, h*h, h*n, x*t, h*t, t*n]
  let f : (J → K) →ₗ[K] (Fin 3 → K) := LinearMap.pi (fun i => F.L (index i))
  let g : W →ₗ[K] (Fin 3 → K) := f.domRestrict W
  have product_supported (j : Fin 3) : products (index j) ∈ W := by
    refine mem_coordinateSection.mpr ⟨Submodule.mem_top, ?_⟩
    intro i hi
    fin_cases j
    · change (h*h) i = 0
      simp [hh i hi]
    · change (h*n) i = 0
      simp [hh i hi]
    · change (h*t) i = 0
      simp [hh i hi]
  let w (j : Fin 3) : W := ⟨products (index j), product_supported j⟩
  have read (i j : Fin 3) : g (w j) i = if i = j then 1 else 0 := by
    change F.L (index i) (products (index j)) = _
    simpa only [products, index_injective.eq_iff] using F.dual (index i) (index j)
  have surjective : Function.Surjective g := by
    intro u
    refine ⟨u 0 • w 0 + u 1 • w 1 + u 2 • w 2, ?_⟩
    funext i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, read, smul_eq_mul]
    fin_cases i <;> norm_num
  have h_in_R : h ∈ C.R := C.pR F.hh.1
  have c_in_R : c ∈ C.R := C.pR (C.vp hc).1
  let cW : W := ⟨c, mem_coordinateSection.mpr ⟨Submodule.mem_top, hs⟩⟩
  let hW : W := ⟨h, mem_coordinateSection.mpr ⟨Submodule.mem_top, hh⟩⟩
  have c_in_ker : cW ∈ g.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact F.zero (index i) c c_in_R
  have h_in_ker : hW ∈ g.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    exact F.zero (index i) h h_in_R
  have cW_ne : cW ≠ 0 := by
    intro hz
    exact hn (congrArg (fun a : W => (a : J → K)) hz)
  have hW_out : hW ∉ (K ∙ cW : Submodule K W) := by
    intro hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have he : a • c = h := congrArg (fun b : W => (b : J → K)) ha
    exact F.nh (he ▸ C.V.smul_mem a hc)
  have pair_le : (K ∙ hW ⊔ K ∙ cW : Submodule K W) ≤ g.ker := by
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h_in_ker)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr c_in_ker)
  have ker_dim := Submodule.finrank_mono pair_le
  rw [Kernel21.D0.line_sum _ hW_out, finrank_span_singleton cW_ne] at ker_dim
  have rank_sum := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surjective, finrank_top,
    Module.finrank_pi, Fintype.card_fin] at rank_sum
  have support_dim : finrank K W ≤ s.ncard := Kernel21.D0.section_bound (K := K) s
  omega

#print axioms center_five05

end Kernel21.D0.FinalSpace.Reads
