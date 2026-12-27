import R21.SRows

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2
variable {K : Type u} [Field K] {U V W : Terms K}

structure Frame (d : Config U V W) where
  x : Vec K
  y : Vec K
  z : Vec K
  l : Vec K
  r : Vec K
  xz : x ⬝ᵥ z = 1
  xp : x ⬝ᵥ d.p = 0
  xq : x ⬝ᵥ d.q = 0
  lp : l ⬝ᵥ d.p = 1
  lq : l ⬝ᵥ d.q = 0
  rp : r ⬝ᵥ d.p = 0
  rq : r ⬝ᵥ d.q = 1
  on : ∀ i : d.J, form x (U i) y ≠ 0
  cap : ∀ i, (Finset.univ.filter fun j : d.J => contract (alpha d.J U x y i) (V j) = 0).card ≤ 7
  nzero : ∀ i, V i ≠ 0
  nparallel : ∀ i j : d.J, i ≠ j → alpha d.J U x y i = alpha d.J U x y j →
    ∀ c : K, V i ≠ c • V j

namespace Frame
variable {d : Config U V W} (f : Frame d)

noncomputable abbrev a := alpha d.J U f.x f.y
noncomputable abbrev B (d : Config U V W) := synth d.J V
noncomputable abbrev read := readout d.J U W f.x f.y
noncomputable abbrev M (v : Vec K) := f.read.comp (injectRow v)
noncomputable abbrev P := f.M d.p
noncomputable abbrev Q := f.M d.q
noncomputable abbrev L := f.P.range ⊔ f.Q.range
noncomputable abbrev N := joint f.a (B d)
noncomputable abbrev g (i : d.J) := stableGroup f.a i
noncomputable abbrev H (i : d.J) := ((B d).comp (block f.a i)).range
noncomputable abbrev D (i : d.J) := f.N ⊓ supportedOn (f.g i)
noncomputable abbrev Z (i : d.J) := f.L ⊓ supportedOn (f.g i)
noncomputable abbrev Y (d : Config U V W) := Space V (supp W d.q d.t)
noncomputable abbrev mult (u y : Vec K) : (d.J → K) →ₗ[K] (d.J → K) :=
  evalD (fun i => (form f.x (U i) f.y)⁻¹ • form u (U i)) y

theorem off : ∀ i ∉ d.J, f.x ᵥ* U i = 0 := d.zero_out f.x f.xp f.xq

theorem base (i : d.J) : f.a i f.y = 1 := inv_mul_cancel₀ (f.on i)

theorem ext_read (w : Vec K) : ∃ k, ∀ y, B d (Split.diag f.a y k) = vecMulVec y w := by
  obtain ⟨A,hA⟩ := rows_surj f.x f.z f.xz w
  exact ⟨f.read A,fun y => (exterior_identity U V W d.h d.J f.x f.y f.off f.on A y).trans
    (congrArg (vecMulVec y) hA)⟩

theorem killP : f.P d.s = 0 := by
  funext i
  change form f.x (U i) f.y * trace (W i * vecMulVec d.p d.s) = 0
  rw [d.testP,mul_zero]

theorem killQ : f.Q d.t = 0 := by
  funext i
  change form f.x (U i) f.y * trace (W i * vecMulVec d.q d.t) = 0
  rw [d.testQ,mul_zero]

theorem map_mem (v w : Vec K) (hv : f.x ⬝ᵥ v = 0) : f.M v w ∈ f.N := by
  have he (y) : B d (Split.diag f.a y (f.M v w)) = 0 := by
    have hh := exterior_identity U V W d.h d.J f.x f.y f.off f.on (vecMulVec v w) y
    rw [vecMul_vecMulVec,hv,zero_smul,vecMulVec_zero] at hh
    exact hh
  refine ⟨?_,he⟩
  have hh := he f.y
  rwa [show Split.diag f.a f.y (f.M v w) = f.M v w by
    funext i; change f.a i f.y * _ = _;rw [f.base,one_mul]] at hh

theorem subN : f.L ≤ f.N := by
  apply sup_le
  · rintro _ ⟨w,rfl⟩; exact f.map_mem d.p _ f.xp
  · rintro _ ⟨w,rfl⟩; exact f.map_mem d.q _ f.xq

theorem action (u y : Vec K) (C : Mat K) :
    B d (f.mult u y (f.read C)) + inside U V W d.J (vecMulVec y u) C =
      vecMulVec y (u ᵥ* C) := by
  let F (i : Fin 21) := (trace (W i * C) * trace (U i * vecMulVec y u)) • V i
  have he : B d (f.mult u y (f.read C)) = ∑ i ∈ d.J, F i := by
    rw [← Finset.sum_attach]
    change (∑ i : d.J, ((form f.x (U i) f.y)⁻¹ * form u (U i) y *
      (form f.x (U i) f.y * trace (W i * C))) • V i) = _
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,trace_outer]
    congr 1
    rw [mul_assoc,mul_left_comm (form u (U i) y),inv_mul_cancel_left₀ (f.on i),mul_comm]
  rw [he,← Matrix.vecMulVec_mul,d.h.cyclic.cyclic]
  exact Finset.sum_add_sum_compl d.J F

end Frame
end R21.S2
