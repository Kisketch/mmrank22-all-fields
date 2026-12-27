import R21.D0Only344
import R21.D0DoubleFinal
set_option autoImplicit false
open Matrix Module MMRank Kernel21.D0
open scoped Classical BigOperators
namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem actual_no_344 (len : Fintype.card I = 21)
    (hd : (p.ZX ∩ p.ZY).ncard = 3) (hX : p.ZX.ncard = 4) (hY : p.ZY.ncard = 4) : False :=
  p.double_transfer len (actual_W_planes len) (actual_every_Y len) hd hX hY

include p in
theorem disjoint_strict_mixed_impossible (len : Fintype.card I = 21) : False := by
  obtain ⟨hd,hX,hY⟩ := p.actual_only_344 len
  exact p.actual_no_344 len hd hX hY

#print axioms actual_no_344
#print axioms disjoint_strict_mixed_impossible
end Kernel21.D0.Pair

universe u
namespace D4R21

theorem raw_strict_mixed_intersection {K : Type u} [Field K]
    (U V W : Fin 21 → Matrix (Fin 3) (Fin 3) K)
    (h : ∀ A B : Matrix (Fin 3) (Fin 3) K,
      B * A = ∑ i, (Matrix.trace (U i * A) * Matrix.trace (V i * B)) • W i)
    (q a z r : Fin 3 → K) (hq : q ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0) (hr : r ≠ 0) :
    let F := {i | a ⬝ᵥ (U i *ᵥ q) ≠ 0}
    let H := {i | r ⬝ᵥ (V i *ᵥ z) ≠ 0}
    F.ncard = 3 → H.ncard = 3 → (F ∩ H).Nonempty := by
  intro F H hF hH
  by_contra hn
  have hsep : Disjoint F H := Set.disjoint_left.mpr (fun i hi hj => hn ⟨i,hi,hj⟩)
  let d := rawBAAlgorithm U V W h
  have eF : supp d.U q a = F := by
    ext i
    simp [supp, F, d, rawBAAlgorithm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have eH : supp d.V z r = H := by
    ext i
    simp [supp, H, d, rawBAAlgorithm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  let p : Kernel21.D0.Pair d :=
    ⟨q,a,z,r,hq,ha,hz,hr,by rwa [eF],by rwa [eH],by rwa [eF,eH]⟩
  exact p.disjoint_strict_mixed_impossible (by decide)

#print axioms raw_strict_mixed_intersection
end D4R21
