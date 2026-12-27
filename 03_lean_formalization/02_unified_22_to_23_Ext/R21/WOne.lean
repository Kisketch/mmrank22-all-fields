import R21.WCost
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K} {f : Frame d η}

namespace Frame
theorem rows (f : Frame d η) (j : Fin 21) (hj : j ∈ f.J) :
    vecMulVec (d.U j *ᵥ η) (fun k => f.r (Pi.single k 1) j) = d.U j := by
  ext a b
  have he := congrFun (f.actual j hj (Pi.single b 1)) a
  rw [Matrix.mulVec_single_one,Matrix.col_apply,Pi.smul_apply,smul_eq_mul,mul_comm] at he
  exact he.symm

theorem vanishing (f : Frame d η) (v : Word K) (hv : v ∈ f.S₂) (y : Col K)
    (hy : y ≠ 0) (hz : v * f.x * f.r y = 0) : f.row v = 0 := by
  have he := f.moment_read v hv y
  rw [hz,map_zero] at he
  funext j
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hy
  have hh : y a * f.row v j = 0 := congrArg (fun X : Box K => X a j) he.symm
  exact (mul_eq_zero.mp hh).resolve_left ha

theorem supported_zero [IsAlgClosed K] (f : Frame d η) (v : Word K) (hv : v ∈ f.S)
    (y : Col K) (hy : y ≠ 0) (hz : v * f.x * f.r y = 0) : v = 0 := by
  have ha : v * f.t * f.x * f.r y = 0 := by
    rw [show v * f.t * f.x * f.r y = v * f.x * f.r y * f.t by ring,hz,zero_mul]
  have hb : v * f.t * f.t * f.x * f.r y = 0 := by
    rw [show v * f.t * f.t * f.x * f.r y = v * f.t * f.x * f.r y * f.t by ring,ha,zero_mul]
  have h0 : v ∈ f.S₂ := stay (stay hv)
  have h1 : v * f.t ∈ f.S₂ := stay (shift hv)
  have h2 : v * f.t * f.t ∈ f.S₂ := shift (shift hv)
  exact f.no_three _ ⟨h0,f.vanishing _ h0 y hy hz⟩ ⟨h1,f.vanishing _ h1 y hy ha⟩
    ⟨h2,f.vanishing _ h2 y hy hb⟩
end Frame

structure OneCase (f : Frame d η) where
  bound : Bounds d
  one : finrank K f.K₁ = 1
  w : f.S₁
  hw : w ∈ f.pair.ker
  hn : w ≠ 0
  i : Fin 21
  hi : i ∈ f.O w

namespace OneCase
variable (p : OneCase f)
def O := f.O p.w
def T := f.J \ p.O
noncomputable def rho := (LinearMap.proj p.i : Word K →ₗ[K] K).comp f.r
theorem eta : p.rho η = 1 := congrFun f.unit_r p.i
theorem inside : p.O ⊆ f.J := f.inside p.w

theorem shared [IsAlgClosed K] (j : Fin 21) (hj : j ∈ p.O) (y : Col K) :
    f.r y j = p.rho y := by
  obtain ⟨a,ha⟩ := f.common p.bound p.one p.w p.hw p.hn y
  exact (ha j hj).trans (ha p.i p.hi).symm

theorem count [IsAlgClosed K] :
    3 ≤ p.O.ncard ∧ p.O.ncard ≤ 4 ∧ finrank K (vs d p.O) + 2 ≤ p.O.ncard := by
  have hu : p.O.ncard ≤ 4 := by
    let s : Col K := fun k => f.r (Pi.single k 1) p.i
    have hs : s ≠ 0 := by
      intro he
      have hh := f.rows p.i (p.inside p.hi)
      change vecMulVec _ s = _ at hh
      rw [he] at hh
      exact (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl p.i).1 (by simpa using hh.symm)
    apply p.bound.rowU s hs
    intro j hj
    refine ⟨d.U j *ᵥ η,?_⟩
    have he : (fun k => f.r (Pi.single k 1) j) = s := funext fun k => p.shared j hj _
    rw [← he]
    exact f.rows j (p.inside hj)
  have hl := f.leak_cost p.w p.hw
  rw [f.cost_one p.bound p.one p.w p.hw p.hn,mul_one] at hl
  have hb : finrank K (vs d p.O) ≠ 0 := by
    intro hz
    have hm : d.V p.i ∈ vs d p.O := Submodule.subset_span ⟨p.i,p.hi,rfl⟩
    rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at hm
    exact (d.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl p.i).2.1 hm
  change finrank K (vs d p.O) + 2 ≤ p.O.ncard at hl
  exact ⟨by omega,hu,hl⟩

end OneCase
end R21.W
