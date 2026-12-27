import R21.GDTop
import R21.TGauge
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.GD
open R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

theorem gauge_double [IsAlgClosed K] (hn : η ≠ 0) (core : d.NormalizedHyperplaneCore)
    (hf : core.F = coordinateHyperplane η) (ht : profile d η = (2,4,1))
    (J : (Mat K)ˣ) (a y h f : ProfileCol K) (ζ : Fin 21 → K) (hy : y ⬝ᵥ a ≠ 0)
    (hp : PairEq d η J a y h f ζ) (haxis : AxisForm d η J a y)
    (p : ProfileCol K) (hh : h ⬝ᵥ p ≠ 0) (hg : (h + (y ⬝ᵥ a) • f) ⬝ᵥ p ≠ 0) :
    ∃ (N : (Mat K)ˣ) (a' f' : ProfileCol K) (A B : Module.End K (PlaneV y)),
      N.val *ᵥ a' = J.val *ᵥ a ∧ y ⬝ᵥ a' ≠ 0 ∧ f' ⬝ᵥ p = 0 ∧
      (∃ q : K, a' = q • a) ∧ (∀ v, y ⬝ᵥ v = 0 → N.val *ᵥ v = J.val *ᵥ v) ∧
      PairEq d η N a' y h f' ζ ∧ AxisForm d η N a' y ∧ B ≠ 0 ∧
      ∀ v, R21.Joint.OneRead d η N a' h f' v.val (A v).val (B v).val := by
  let r := (f ⬝ᵥ p)/(h ⬝ᵥ p)
  have heq : r * (h ⬝ᵥ p) = f ⬝ᵥ p := div_mul_cancel₀ _ hh
  have hr : 1 + r * (y ⬝ᵥ a) ≠ 0 := by
    intro h0
    apply hg
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    linear_combination (h ⬝ᵥ p) * h0 - (y ⬝ᵥ a) * heq
  obtain ⟨N,hN⟩ := shear_unit J a y r hr
  let a' := (1 + r * (y ⬝ᵥ a))⁻¹ • a
  let f' := f - r • h
  have hy' : y ⬝ᵥ a' ≠ 0 := by
    unfold a'
    rw [dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr) hy
  have ha0 : a' ≠ 0 := fun h => hy' (by rw [h,dotProduct_zero])
  have hy0 : y ≠ 0 := fun h => hy (by rw [h,zero_dotProduct])
  have hp' := shear_pair J N a y h f ζ hp r hr hN
  have hax := shear_axis J N a y r hr hN haxis
  obtain ⟨A,B,hobs⟩ := choose_operators d η N a' y h f'
    (observation d η hn core hf (by rw [ht]) N a' y h f' ha0 hy0 hax hp'.1 hp'.2.1 hp'.2.2.1)
  refine ⟨N,a',f',A,B,shear_top J N a y r hr hN,hy',?_,
    ⟨_,rfl⟩,?_,hp',hax,second_nonzero d η hn core hf N a' y h f' ha0 hy0 ζ hp' A B hobs,hobs⟩
  · unfold f'
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,heq,sub_self]
  intro v hv
  rw [hN,shear_apply,hv,mul_zero,zero_smul,add_zero]

theorem kill_shared (b : PhysicalAtom d) {k : Fin 21} (hk : k ∈ b.support)
    {x : ProfileCol K} (hx : b.last ⬝ᵥ x = 0) : d.V k *ᵥ x = 0 := by
  funext j
  have hm := (mem_matricesInto _ _).mp (b.V_mem hk) (show d.V k j ∈ (d.V k).vecMulLinear.range from
    ⟨Pi.single j 1,by simp;rfl⟩)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
  change d.V k j ⬝ᵥ x = 0
  rw [← hr,smul_dotProduct,hx,smul_zero]

theorem visibility [IsAlgClosed K] (hn : η ≠ 0) (hg : W72Generic d η)
    (core : d.NormalizedHyperplaneCore) (hf : core.F = coordinateHyperplane η)
    (ht : profile d η = (2,4,1)) (J : (Mat K)ˣ) (a y h f : ProfileCol K)
    (ha : a ≠ 0) (hy : y ≠ 0) (ax : AxisForm d η J a y)
    (ζ : Fin 21 → K) (hp : PairEq d η J a y h f ζ)
    (b : PhysicalAtom d) (c : PhysicalAtom d.rotate)
    (hab : a ⬝ᵥ b.first = 0) (hbx : b.last ⬝ᵥ (J.val *ᵥ a) = 0)
    (hh : h ⬝ᵥ c.first ≠ 0) {i j : Fin 21}
    (hi : i ∈ c.support) (hj : j ∈ c.support) (hne : i ≠ j)
    (hxi : d.V i *ᵥ (J.val *ᵥ a) ≠ 0) (hxj : d.V j *ᵥ (J.val *ᵥ a) ≠ 0) :
    (h + (y ⬝ᵥ a) • f) ⬝ᵥ c.first ≠ 0 ∧ c.last ⬝ᵥ y ≠ 0 ∧
    LinearIndependent K ![d.U i *ᵥ η,d.U j *ᵥ η] := by
  have hnz (m : Fin 21) (hm : d.V m *ᵥ (J.val *ᵥ a) ≠ 0) :
      a ⬝ᵥ (d.U m *ᵥ η) ≠ 0 := fun h0 =>
    hm (zero_read hn hg core hf ht J a y ha hy ax m h0 a h0)
  obtain ⟨g,hl⟩ := distinct_reads c hi hj hne J a y h f ζ hp hh hxi hxj (hnz i hxi) (hnz j hxj)
  obtain ⟨k,hb,hk⟩ := adjacent b c
  have hik : i ≠ k := by rintro rfl;exact hxi (kill_shared b hb hbx)
  have hjk : j ≠ k := by rintro rfl;exact hxj (kill_shared b hb hbx)
  obtain ⟨w,hw,hfree⟩ := erase_common d η hn core hf ht b k hb
  have hwi := visible_word hn core hf ht J a y ha hy ax b c hab hk hb hi hj hik hne hxj w hw hfree
  exact ⟨g,top_nonzero hn J a y ha hy ax c w hfree hi hj hk hne hik hjk hw hwi hxi hl,hl⟩

end R21.GD
