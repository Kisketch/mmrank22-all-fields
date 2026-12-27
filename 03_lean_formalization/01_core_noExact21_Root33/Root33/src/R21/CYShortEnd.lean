import R21.CYRepeat
import R21.NPivot

set_option autoImplicit false
set_option maxHeartbeats 1050000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Route R21.Joint
open scoped Classical
namespace R21.CY
variable {K : Type*} [Field K] {d : Alg21 K} {η : ProfileCol K}
open R21.Pole R21.Flat

theorem good_pick {a d : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (hy : FixedDirections a p) (hd : d ∈ orbit a)
    (c : PhysicalAtom d.rotate) (q : ProfileCol K) (hq : q ≠ 0) :
    ∃ ξ η, ∃ o : Data d c ξ η, (¬ ∃ r : K, q = r • η) ∧
      (∀ l, d.U l *ᵥ η ∈ K ∙ o.y → d.U l ∈ fixedColumnSpace (Q := Fin 3) o.y) := by
  obtain ⟨ξ,Y,_,hY,h⟩ := fixed_y hr hy hd c
  obtain ⟨g,hg,hgood⟩ := polynomial_open_matrixSubspaceGeneric d.U (fun _ : Unit => K ∙ Y)
  obtain ⟨η,hη,⟨_,o,s,hs,he⟩,hne⟩ := GD.avoid_along h q hq g hg
  refine ⟨ξ,η,o,hne,?_⟩
  intro l hl
  obtain ⟨r,hr'⟩ := Submodule.mem_span_singleton.mp hl
  have h0 : d.U l *ᵥ η ∈ K ∙ Y := Submodule.mem_span_singleton.mpr
    ⟨r*s,by rw [← smul_smul,← he,hr']⟩
  have hall (v : ProfileCol K) : d.U l *ᵥ v ∈ K ∙ Y := hgood η hη () l h0 v
  choose u hu using fun j => Submodule.mem_span_singleton.mp (hall (Pi.single j 1))
  refine ⟨s⁻¹ • u,?_⟩
  change vecMulVec o.y (s⁻¹ • u) = d.U l
  rw [he,smul_vecMulVec,vecMulVec_smul,smul_inv_smul₀ hs]
  ext i j
  have hh := congrFun (hu j) i
  simpa [vecMulVec_apply,mulVec,smul_eq_mul,mul_comm] using hh

theorem short_end [IsAlgClosed K] {a : Alg21 K} {p : MvPolynomial (Fin 3) K}
    (hr : Remaining a p) (ho : OffAnchor a p) (hy : FixedDirections a p)
    (h : ∀ d ∈ orbit a, ∀ (c : PhysicalAtom d.rotate) (ξ : Fin 21) (η : ProfileCol K)
      (o : Data d c ξ η),
      (∀ l, d.U l *ᵥ η ∈ K ∙ o.y → d.U l ∈ fixedColumnSpace (Q := Fin 3) o.y) →
      ∀ i j : Fin 21, i ≠ j → d.U i *ᵥ η ∈ K ∙ o.y → d.U j *ᵥ η ∈ K ∙ o.y →
        d.W i ∈ fixedColumnSpace (Q := Fin 3) o.x ∧
        LinearIndependent K ![d.V i *ᵥ o.x,d.V j *ᵥ o.x]) : False := by
  obtain ⟨t,ht⟩ : ∃ t, OpenAt p t := by
    by_contra! hh
    exact hr.1 (MvPolynomial.funext (by simpa [OpenAt] using hh))
  have ha : a ∈ orbit a := List.mem_cons_self
  have hj := (ho.1.1.1.1.1 t ht).1.1
  obtain ⟨c⟩ := (hj _ (cycle_mem ha)).2
  obtain ⟨i,η,o,_,hfix⟩ := good_pick hr hy ha c (1 : ProfileCol K) one_ne_zero
  obtain ⟨j,hji,hj'⟩ := Terminal.other_pivot o i
  have hWi := (h _ ha c i η o hfix i j hji.symm o.hyξ hj').1
  have hWj := (h _ ha c i η o hfix j i hji hj' o.hyξ).1
  let d := a.rotate.rotate
  have hd : d ∈ orbit a := cycle_mem (cycle_mem ha)
  obtain ⟨c'⟩ := (hj _ (cycle_mem hd)).2
  obtain ⟨ξ,θ,z,hne,hfix'⟩ := good_pick hr hy hd c' o.y o.yn
  have hcol (k : Fin 21) (hk : a.W k ∈ fixedColumnSpace (Q := Fin 3) o.x) :
      d.U k *ᵥ θ ∈ K ∙ o.x := by
    obtain ⟨r,hr'⟩ := hk
    change vecMulVec o.x r = d.U k at hr'
    rw [← hr',vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hi : d.V i ∈ fixedColumnSpace (Q := Fin 3) o.y := hfix i o.hyξ
  have hj0 : d.V j ∈ fixedColumnSpace (Q := Fin 3) o.y := hfix j hj'
  have hx := z.repeated hji.symm (hcol i hWi) (hcol j hWj) hi hj0 o.yn hne
  have subset : (K ∙ o.x) ≤ K ∙ z.y := by rw [Submodule.span_singleton_le_iff_mem];exact hx
  have hli := (h _ hd c' ξ θ z hfix' i j hji.symm (subset (hcol i hWi)) (subset (hcol j hWj))).2
  obtain ⟨v,hv⟩ := hi
  obtain ⟨w,hw⟩ := hj0
  change vecMulVec o.y v = d.V i at hv
  change vecMulVec o.y w = d.V j at hw
  rw [← hv,← hw,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
    linearIndependent_fin2] at hli
  have hn : w ⬝ᵥ z.x ≠ 0 := fun hz => hli.1 (show (w ⬝ᵥ z.x) • o.y = 0 by rw [hz,zero_smul])
  exact hli.2 ((v ⬝ᵥ z.x)/(w ⬝ᵥ z.x)) (show ((v ⬝ᵥ z.x)/(w ⬝ᵥ z.x)) • ((w ⬝ᵥ z.x) • o.y) = (v ⬝ᵥ z.x) • o.y by
    rw [smul_smul,div_mul_cancel₀ _ hn])

#print axioms short_end
end R21.CY

