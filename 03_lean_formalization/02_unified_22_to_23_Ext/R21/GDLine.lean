import R21.GDCoords

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i j : Fin 21}
namespace Coords
variable (A : Coords d c e ξ i j)

noncomputable abbrev L := readForm (d.U ξ) A.s
noncomputable abbrev N := readForm (d.U ξ) A.g
noncomputable def B (η : ProfileCol K) := A.L η • A.g - A.N η • A.s
noncomputable abbrev n := testRow e A.t
noncomputable abbrev z := testRow e A.k

theorem skip (k : Fin 21) (hk : k ∉ c.support) : A.s ⬝ᵥ (d.U k *ᵥ c.first) = 0 := by
  obtain ⟨a,_,ha⟩ := A.hs
  rw [ha,smul_dotProduct,not_ne_iff.mp (mt (support_read c k).mp hk),smul_zero]
theorem Lp : A.L c.first = 0 := A.skip ξ A.hξc
theorem st : A.s ⬝ᵥ (d.U A.t *ᵥ c.first) = 0 := by
  obtain ⟨a,_,ha⟩ := A.hs
  rw [ha,smul_dotProduct,other_kill A.hk A.he A.ht A.htk,smul_zero]
theorem sr (u : ProfileCol K) : A.s ⬝ᵥ (d.U A.r *ᵥ u) = 0 := by
  obtain ⟨a,_,ha⟩ := A.hs
  rw [ha,smul_dotProduct,other_kill A.hk A.he A.hr A.hrk,smul_zero]

theorem split (a b : K) : ∃ u, A.L u = a ∧ A.N u = b := by
  let m := d.U A.k *ᵥ c.first
  let n := d.U A.t *ᵥ c.first
  let r := d.U A.r *ᵥ c.first
  let v := (a/(A.l ⬝ᵥ m)) • m + (b/(A.l ⬝ᵥ n)) • n - ((a+b)/(A.l ⬝ᵥ r)) • r
  have hv : v ∈ (d.U ξ).mulVecLin.range := by
    rw [A.hplane]
    change A.l ⬝ᵥ v = 0
    simp only [v,m,n,r,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
      div_mul_cancel₀ _ A.hlk,div_mul_cancel₀ _ A.hlt,div_mul_cancel₀ _ A.hlr,sub_self]
  obtain ⟨u,hu⟩ := hv
  change d.U ξ *ᵥ u = v at hu
  refine ⟨u,?_⟩
  change A.s ⬝ᵥ (d.U ξ *ᵥ u) = a ∧ A.g ⬝ᵥ (d.U ξ *ᵥ u) = b
  simp only [hu,v,m,n,r,dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,A.hsk,
    A.hgk,A.hgt,A.hgr,A.st,A.sr,div_mul_cancel₀ _ A.hlk,div_mul_cancel₀ _ A.hlt,
    mul_zero,add_zero,zero_add,sub_zero,and_self]

theorem regular (o : Column d c ξ i j η) : A.L η ≠ 0 ∧ A.B η ⬝ᵥ o.y = 0 ∧
    LinearIndependent K ![A.B η,A.l] := by
  obtain ⟨a,ha,he⟩ := A.hs
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp o.hY
  have hn : m ≠ 0 := fun h => o.hY0 (by rw [← hm,h,zero_smul])
  have hL : A.L η ≠ 0 := by
    change A.s ⬝ᵥ (d.U ξ *ᵥ η) ≠ 0
    rw [he,← hm,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero hn (mul_ne_zero ha o.hsy)
  refine ⟨hL,?_,?_⟩
  · apply mul_left_cancel₀ hn
    rw [← smul_eq_mul,← dotProduct_smul,hm,B,sub_dotProduct,smul_dotProduct,
      smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_zero]
    exact sub_eq_zero.mpr (mul_comm (A.L η) (A.N η))
  rw [linearIndependent_fin2]
  refine ⟨A.hl,?_⟩
  intro u hu
  change u • A.l = A.B η at hu
  have h0 := congrArg (fun v => v ⬝ᵥ (d.U A.r *ᵥ c.first)) hu
  rw [B,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,A.hgr,A.sr,
    smul_zero,smul_zero,sub_zero,smul_eq_mul] at h0
  have hh := congrArg (fun v => v ⬝ᵥ (d.U A.t *ᵥ c.first)) hu
  rw [(mul_eq_zero.mp h0).resolve_right A.hlr,zero_smul,zero_dotProduct,B,
    sub_dotProduct,smul_dotProduct,smul_dotProduct,A.hgt,A.st,smul_zero,sub_zero,smul_eq_mul] at hh
  exact (mul_ne_zero hL A.hlt) hh.symm

end Coords
end R21.GD

