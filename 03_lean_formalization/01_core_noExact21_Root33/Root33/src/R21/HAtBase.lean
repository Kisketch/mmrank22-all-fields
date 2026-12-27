import R21.HSideFactor
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open MvPolynomial
open scoped Classical
namespace R21.Solo
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

variable {c : PhysicalAtom d.rotate} {e : PhysicalAtom d.rotate.rotate} {ξ i : Fin 21}
namespace Axes
variable {A : Axes d c e ξ i}

namespace Plane
variable (F : Plane A) {p : MvPolynomial (Fin 3) K} [Infinite K]

namespace Variation
variable {F : Plane A} (V : Variation F p)

noncomputable def sideForm (A : Axes d c e ξ i) (u : ProfileCol K) : Form K :=
  (A.m ⬝ᵥ u) • readForm (d.U ξ) A.n - (A.n ⬝ᵥ u) • readForm (d.U ξ) A.m

theorem side_eval (A : Axes d c e ξ i) (u t : ProfileCol K) :
    sideForm A u t = A.side t ⬝ᵥ u := by
  rw [sideForm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    side,sub_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul,mul_comm]

theorem Xbase (F : Plane A) : F.X c.first = 1 := by simp [X,← F.h0,Basis.coord_apply]

theorem side_at_base {a : K} (hδ : Germ V.P c.first V.δ a)
    (u : ProfileCol K) (hu : c.last ⬝ᵥ u = 0) : A.side c.first ⬝ᵥ u = 0 := by
  obtain ⟨g,hg,he⟩ := V.side_factor u hu
  have hG : Germ V.P c.first (fun t => F.X t * sideForm A u t) (a*0) := by
    apply (hδ.mul hg).congr
    intro t ht
    rw [side_eval,he t ht]
  have hh := hG.value V.dense ((GD.Regular.lin F.X).mul (GD.Regular.lin (sideForm A u)))
  rwa [Xbase,one_mul,side_eval,mul_zero] at hh

theorem at_base {a : K} (hδ : Germ V.P c.first V.δ a) (z : ProfileCol K) :
    A.side c.first ⬝ᵥ z = 0 := by
  let m := d.U A.k *ᵥ c.first
  have hm : c.last ⬝ᵥ m ≠ 0 := primary_p (A := A) _ A.hk
  have h0 : A.side c.first ⬝ᵥ m = 0 := by
    unfold m
    rw [side,sub_dotProduct,smul_dotProduct,smul_dotProduct,off_row A.hr A.he A.hrk A.n A.hn,
      off_row A.ht A.he A.htk A.m A.hm,smul_zero,smul_zero,sub_zero]
  let v := z - ((c.last ⬝ᵥ z)/(c.last ⬝ᵥ m)) • m
  have hh := V.side_at_base hδ v (by
    unfold v
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hm,sub_self])
  unfold v at hh
  rwa [dotProduct_sub,dotProduct_smul,h0,smul_zero,sub_zero] at hh

theorem not_double_zero : ¬ Germ V.P c.first V.δ 0 := by
  intro h0
  have hF : R21.Joint.Dense (F.At p) := by
    intro q hq
    obtain ⟨t,ht,h⟩ := V.dense q hq
    exact ⟨t,ht,V.valid t h⟩
  obtain ⟨t,u,_,_,_,_,hu,hne⟩ := F.flat_witness hF
  obtain ⟨g,hg,he⟩ := V.side_factor u hu
  have hX : F.X c.first ≠ 0 := by rw [Xbase];exact one_ne_zero
  let P := fun t => V.P t ∧ F.X t ≠ 0
  have hd : R21.Joint.Dense P := dense_avoid V.dense F.X (fun h => hX (DFunLike.congr_fun h _))
  have restrict {f : ProfileCol K → K} (h : Germ V.P c.first f 0) : Germ P c.first f 0 := by
    obtain ⟨D,N,hD,hN,h⟩ := h
    exact ⟨D,N,hD,hN,fun v hv => h v hv.1⟩
  have hq : Germ P c.first (fun v => g v / F.X v) 0 := by
    have hg' := (Germ.lin F.X).solve (restrict hg) hX (fun v => g v / F.X v)
      (fun v hv => mul_div_cancel₀ _ hv.2)
    simpa using hg'
  have hn : sideForm A u = 0 := Germ.no_linear_product hd (restrict h0) hq _ (by
    intro v hv
    rw [side_eval,← mul_div_assoc,← he v hv.1,mul_div_cancel_left₀ _ hv.2])
  exact hne (by rw [← side_eval,hn,LinearMap.zero_apply])

#print axioms at_base
#print axioms not_double_zero
end Variation
end Plane
end Axes
end R21.Solo
