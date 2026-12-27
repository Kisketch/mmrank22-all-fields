import R21.D4TailDecomp05b
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0.FinalSpace
variable {K J : Type*} [Field K] [Fintype J] (C : FinalSpace K J)

structure Reads (C : FinalSpace K J) (x y h t n : J → K) where
  hx : x ∈ C.X
  hy : y ∈ C.Y
  nx : x ∉ C.Y
  ny : y ∉ C.X
  hh : h ∈ C.D
  nh : h ∉ C.V
  ht : t ∈ C.P
  nt : t ∉ C.D
  hn : n ∈ C.Q
  nn : n ∉ C.D
  L : Fin 6 → (J → K) →ₗ[K] K
  zero : ∀ i, ∀ w ∈ C.R, L i w = 0
  dual : ∀ i j, L i ((![y*n,h*h,h*n,x*t,h*t,t*n] : Fin 6 → J → K) j) =
      if i = j then 1 else 0

theorem pick_tail (x y : J → K) (hx : x ∈ C.X) (hy : y ∈ C.Y)
    (nx : x ∉ C.Y) (ny : y ∉ C.X) :
    ∃ h t n : J → K, Nonempty (Reads C x y h t n) := by
  have h1 : ¬ C.D ≤ C.V := fun h =>
    (by have hh := Submodule.finrank_mono h
        have h4 : finrank K C.D = 4 := C.hd
        have h3 : finrank K C.V = 3 := C.rv
        omega)
  have h2 : ¬ C.P ≤ C.D := fun h =>
    (by have hh := Submodule.finrank_mono h
        have h4 : finrank K C.D = 4 := C.hd
        have h5 := C.rp
        omega)
  have h3 : ¬ C.Q ≤ C.D := fun h =>
    (by have hh := Submodule.finrank_mono h
        have h4 : finrank K C.D = 4 := C.hd
        have h5 := C.rq
        omega)
  obtain ⟨h,hh,nh⟩ := Set.not_subset.mp h1
  obtain ⟨t,ht,nt⟩ := Set.not_subset.mp h2
  obtain ⟨n,hn,nn⟩ := Set.not_subset.mp h3
  obtain ⟨L,hL,he⟩ := C.tail_dual05 x y h t n hx nx hy ny hh nh ht nt hn nn
  exact ⟨h,t,n,⟨⟨hx,hy,nx,ny,hh,nh,ht,nt,hn,nn,L,hL,he⟩⟩⟩

namespace Reads
variable {C : FinalSpace K J} {x y h t n : J → K} (F : Reads C x y h t n)
include F

theorem expand (w : J → K) (hw : w ∈ C.R) : ∃ a b c d e f : K,
    w = a • (1 : J → K) + b • x + c • y + d • h + e • t + f • n :=
  C.tail_decomp05 x y h t n F.hx F.nx F.hy F.ny F.hh F.nh F.ht F.nt F.hn F.nn w hw

theorem onX (i : Fin 6) (z : J → K) (hz : z ∈ C.Q) : F.L i (x*z) = 0 :=
  F.zero _ _ (C.left (Submodule.mul_mem_mul F.hx hz))

theorem onY (i : Fin 6) (z : J → K) (hz : z ∈ C.P) : F.L i (y*z) = 0 := by
  rw [mul_comm]
  exact F.zero _ _ (C.right (Submodule.mul_mem_mul hz F.hy))

theorem readX (w : J → K) (hw : w ∈ C.R) (i : Fin 6) (hi : i ≠ 3) :
    F.L i (x*w) = 0 := by
  have htQ : t ∉ C.Q := fun ht => F.nt ⟨F.ht,ht⟩
  have hR : K ∙ t ⊔ C.Q = C.R := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.pR F.ht)) C.qR
    · rw [line_sum _ htQ,C.rq,C.rr]
  rw [← hR] at hw
  obtain ⟨c,z,hz,rfl⟩ := expand_one hw
  have ht : F.L i (x*t) = 0 := (F.dual i 3).trans (if_neg hi)
  rw [mul_add,mul_smul_comm,map_add,map_smul,ht,F.onX i _ hz,smul_zero,zero_add]

end Reads
#print axioms pick_tail
#print axioms Reads.readX
end Kernel21.D0.FinalSpace
