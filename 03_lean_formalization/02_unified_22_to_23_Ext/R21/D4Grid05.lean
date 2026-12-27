import R21.D4Stable05
import R21.D4Binary05b
set_option autoImplicit false
open Matrix Module MMRank
open scoped Classical
namespace Kernel21.D0.FinalSpace
variable {K J : Type*} [Field K] [Fintype J] (C : FinalSpace K J)

theorem joint_line05 (x : J → K) (hx : x ∈ C.X) (hy : x ∈ C.Y) :
    x ∈ K ∙ (1 : J → K) := by
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by rw [C.card];decide)
  have ht := Submodule.finrank_sup_add_finrank_inf_eq C.X C.Y
  rw [C.rx,C.ry,C.rv] at ht
  have hd : finrank K ↥(C.X ⊓ C.Y) = 1 := by omega
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hd
    (show (1:J → K) ∈ C.X ⊓ C.Y from ⟨C.hx,C.hy⟩) one_ne_zero
  rw [← he]
  exact ⟨hx,hy⟩

theorem axes05 : ∃ x ∈ C.X, x ∉ C.Y ∧ ∃ y ∈ C.Y, y ∉ C.X := by
  have h : ¬ C.X ≤ C.Y := fun hl => by
    have hh := C.rv
    rw [sup_eq_right.mpr hl,C.ry] at hh
    omega
  have k : ¬ C.Y ≤ C.X := fun hl => by
    have hh := C.rv
    rw [sup_eq_left.mpr hl,C.rx] at hh
    omega
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
  exact ⟨x,hx,hn,Set.not_subset.mp k⟩

theorem mult_x05 : ∀ u ∈ C.X, ∀ v ∈ C.X, u * v ∈ C.X := by
  obtain ⟨x,hx,nx,y,hy,ny⟩ := C.axes05
  obtain ⟨h,t,n,⟨F⟩⟩ := C.pick_tail x y hx hy nx ny
  have hxn : x ∉ K ∙ (1:J → K) :=
    fun m => nx (((Submodule.span_singleton_le_iff_mem _ _).mpr C.hy) m)
  intro u hu v hv
  obtain ⟨a,b,rfl⟩ := axis_decompose C.hx C.rx hx hxn hu
  have hxv : x*v ∈ C.X := by
    obtain ⟨c,d,rfl⟩ := axis_decompose C.hx C.rx hx hxn hv
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one]
    exact C.X.add_mem (C.X.smul_mem c F.square_x) (C.X.smul_mem d hx)
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
  exact C.X.add_mem (C.X.smul_mem a hxv) (C.X.smul_mem b hv)

theorem grid05 :
    ∃ x ∈ C.X, ∃ y ∈ C.Y, x ∉ C.Y ∧ y ∉ C.X ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
      (∃ i, x i = 0 ∧ y i = 0) ∧ (∃ i, x i = 0 ∧ y i = 1) ∧
      (∃ i, x i = 1 ∧ y i = 0) := by
  obtain ⟨x,hx,y,hy,nx,ny,bx,by',_,_,h1,h2,h3⟩ := binary_joint05 C.X C.Y C.rx C.ry C.rv C.hx C.hy
    C.mult_x05 C.flip.mult_x05
  exact ⟨x,hx,y,hy,fun h => nx (C.joint_line05 x hx h),
    fun h => ny (C.joint_line05 y h hy),bx,by',h1,h2,h3⟩

theorem at_word05 (x y : J → K) (hx : x ∈ C.X) (hy : y ∈ C.Y)
    (nx : x ∉ C.Y) (ny : y ∉ C.X)
    (h : J → K) (hh : h ∈ C.D) (nh : h ∉ C.V) :
    ∃ t n, Nonempty (Reads C x y h t n) := by
  obtain ⟨_,t,n,⟨F⟩⟩ := C.pick_tail x y hx hy nx ny
  obtain ⟨L,h0,he⟩ := C.tail_dual05 x y h t n hx nx hy ny hh nh F.ht F.nt F.hn F.nn
  exact ⟨t,n,⟨⟨hx,hy,nx,ny,hh,nh,F.ht,F.nt,F.hn,F.nn,L,h0,he⟩⟩⟩

theorem product_in_V05 (x y : J → K) (hx : x ∈ C.X) (hy : y ∈ C.Y)
    (nx : x ∉ C.Y) (ny : y ∉ C.X)
    (bx : ∀ i, x i = 0 ∨ x i = 1) (by' : ∀ i, y i = 0 ∨ y i = 1) :
    x*y ∈ C.V := by
  obtain ⟨_,_,_,⟨F⟩⟩ := C.pick_tail x y hx hy nx ny
  have hm : x*y ∈ C.D := F.stable_D y (C.yd hy)
  by_contra hn
  obtain ⟨_,_,⟨T⟩⟩ := C.at_word05 x y hx hy nx ny _ hm hn
  have heq : (x*y)*(x*y) = x*y := by
    funext i
    rcases bx i with h|h <;> rcases by' i with k|k <;> simp [h,k]
  have h1 : T.L 1 ((x*y)*(x*y)) = 1 := (T.dual 1 1).trans (if_pos rfl)
  rw [heq,T.zero 1 _ (C.pR hm.1)] at h1
  exact zero_ne_one h1

#print axioms grid05
#print axioms product_in_V05
end Kernel21.D0.FinalSpace
