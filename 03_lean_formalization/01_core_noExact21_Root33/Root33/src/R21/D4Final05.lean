import R21.D4Grid05
import R21.D4Center05b
import R21.D4Edge05
import R21.D4Count05
import R21.D4TailActual05
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace Kernel21.D0
namespace FinalSpace
variable {K J : Type*} [Field K] [Fintype J] (C : FinalSpace K J)

theorem edge_into05 (x y : J → K) (hx : x ∈ C.X) (hy : y ∈ C.Y)
    (nx : x ∉ C.Y) (ny : y ∉ C.X) (hxy : x*y = 0)
    (bx : ∀ i, x i = 0 ∨ x i = 1) (h : J → K) (hh : h ∈ C.D) : x*h ∈ C.V := by
  obtain ⟨_,_,_,⟨F⟩⟩ := C.pick_tail x y hx hy nx ny
  have hm := F.stable_D h hh
  by_contra hn
  obtain ⟨_,_,⟨T⟩⟩ := C.at_word05 x y hx hy nx ny _ hm hn
  exact T.edge_impossible05 hxy (by funext i; rcases bx i with hi|hi <;> simp [hi])

include C in
theorem impossible05 : False := by
  obtain ⟨x,hx,y,hy,nx,ny,bx,by',h00,h01,h10⟩ := C.grid05
  have hnx : x ∉ K ∙ (1:J → K) := fun h =>
    nx (((Submodule.span_singleton_le_iff_mem _ _).mpr C.hy) h)
  have hny : y ∉ K ∙ (1:J → K) := fun h =>
    ny (((Submodule.span_singleton_le_iff_mem _ _).mpr C.hx) h)
  have hxy : x*y = 0 := by
    apply binary_disjoint05 x y bx by' h00 h01 h10
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (C.product_in_V05 x y hx hy nx ny bx by')
    obtain ⟨a,b,rfl⟩ := axis_decompose C.hx C.rx hx hnx hu
    obtain ⟨c,d,rfl⟩ := axis_decompose C.hy C.ry hy hny hv
    refine ⟨b+d,a,c,?_⟩
    rw [← he,add_smul]
    abel
  obtain ⟨h,_,_,⟨F⟩⟩ := C.pick_tail x y hx hy nx ny
  have hxv := C.edge_into05 x y hx hy nx ny hxy bx h F.hh
  have hyv : y*h ∈ C.V := by
    have hm := C.flip.edge_into05 y x hy hx ny nx (by rw [mul_comm,hxy]) by' h ⟨F.hh.2,F.hh.1⟩
    change y*h ∈ C.Y ⊔ C.X at hm
    rwa [sup_comm] at hm
  let u := h - (x*h + y*h)
  have hv := C.V.add_mem hxv hyv
  have hu : u ∈ C.D := C.D.sub_mem F.hh (C.vp hv)
  have hun : u ∉ C.V := fun h0 => F.nh (by simpa [u] using C.V.add_mem h0 hv)
  obtain ⟨_,_,⟨T⟩⟩ := C.at_word05 x y hx hy nx ny u hu hun
  let s := {i | x i = 0 ∧ y i = 0}
  let c := (1 : J → K) - (x+y)
  have hc : c ∈ C.V := C.V.sub_mem (Submodule.mem_sup_left C.hx)
    (Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩)
  have hcn : c ≠ 0 := by
    obtain ⟨i,hi,hj⟩ := h00
    intro h0
    have := congrFun h0 i
    simp [c,hi,hj] at this
  have hs (i) (hi : i ∉ s) : c i = 0 := by
    have hp : x i * y i = 0 := congrFun hxy i
    rcases bx i with h|h <;> rcases by' i with k|k <;> simp [c,s,h,k] at hi hp ⊢
  have hs' (i) (hi : i ∉ s) : u i = 0 := by
    have he : u = c*h := by unfold c u;rw [sub_mul,one_mul,add_mul]
    rw [he,Pi.mul_apply,hs i hi,zero_mul]
  have h5 := T.center_five05 s c hc hcn hs hs'
  have h4 : s.ncard ≤ 4 := center_bound05 x y C.card hxy
    (C.sx x hx (fun h => nx (h.symm ▸ C.Y.zero_mem)))
    (C.sy y hy (fun h => ny (h.symm ▸ C.X.zero_mem)))
  omega

#print axioms impossible05
end FinalSpace

namespace Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem actual_no_333 (len : Fintype.card I = 21)
    (hX : p.ZX.ncard = 3) (hY : p.ZY.ncard = 3) : False := by
  let : Infinite (RatFunc K) := ratFunc_infinite K
  let q := p.extend (algebraMap K (RatFunc K))
  obtain ⟨e,x,y,hc,_⟩ := p.actual_matching_four len hX hY
  obtain ⟨C⟩ := q.realize_final05 e len x y hc.2.1 hc.2.2.1
    (by unfold q;rw [p.lift_X,hX]) (by unfold q;rw [p.lift_Y,hY])
  exact C.impossible05

theorem actual_only_344 (len : Fintype.card I = 21) :
    (p.ZX ∩ p.ZY).ncard = 3 ∧ p.ZX.ncard = 4 ∧ p.ZY.ncard = 4 := by
  refine ⟨p.actual_three len,?_⟩
  rcases p.actual_equal_holes len with h|h
  · exact False.elim (p.actual_no_333 len h.1 h.2)
  · exact h

#print axioms actual_no_333
#print axioms actual_only_344
end Pair
end Kernel21.D0
