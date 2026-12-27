import R21.TNormalize
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Pure R21.Flat R21.Joint R21.Route MvPolynomial
open scoped Classical Matrix
namespace R21.Pole
variable {K : Type*} [Field K]

theorem cross_along (p t h : ProfileCol K) (hh : h ≠ 0)
    (hp : h ⬝ᵥ p = 0) (ht : h ⬝ᵥ t = 0) : ∃ k : K, p ⨯₃ t = k • h := by
  by_cases h0 : p ⨯₃ t = 0
  · exact ⟨0,by rw [h0,zero_smul]⟩
  exact two_q_annihilators_detect_line h p t (p ⨯₃ t) hh hp ht
    (crossProduct_ne_zero_iff_linearIndependent.mp h0)
    (by rw [dotProduct_comm,dot_self_cross]) (by rw [dotProduct_comm,dot_cross_self])

theorem transverse (A B : Form K) (p : ProfileCol K) (hp : A p ≠ 0)
    (hb : OnPlane A (poly B)) :
    ∃ u : ProfileCol K, A u = 0 ∧
      OnPlane A (poly ((dotProductBilin K K u).comp (crossProduct p))) := by
  obtain ⟨v,hv,hb⟩ := hb
  rw [poly_eval] at hb
  have hv0 : v ≠ 0 := fun h => hb (h ▸ map_zero B)
  have hi : LinearIndependent K ![p,v] := by
    rw [linearIndependent_fin2]
    refine ⟨hv0,fun k hk => ?_⟩
    change k • v = p at hk
    exact hp (by rw [← hk,map_smul,hv,smul_zero])
  have hc := crossProduct_ne_zero_iff_linearIndependent.mpr hi
  obtain ⟨z,hz⟩ := exists_dotProduct_eq_one _ hc
  let u := z - (A z / A p) • p
  refine ⟨u,by unfold u;rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self],
    v,hv,?_⟩
  rw [poly_eval]
  change u ⬝ᵥ (p ⨯₃ v) ≠ 0
  rw [show u = z - _ from rfl,sub_dotProduct,smul_dotProduct,dot_self_cross,
    smul_zero,sub_zero,hz]
  exact one_ne_zero

def DoubleRead (d : Alg21 K) (p l r g e : ProfileCol K)
    (A B : Form K) (t : ProfileCol K) : Prop :=
  ∃ (u : Fin 21 → Kˣ) (J : (Mat K)ˣ) (a y h f : ProfileCol K) (z : Fin 21 → K),
    PairEq (d.rescale u) t J a y h f z ∧
    h ⬝ᵥ p = 0 ∧ y ⬝ᵥ (A t • l - B t • r) = 0 ∧ g ⬝ᵥ (J.val *ᵥ a) = 0 ∧
    J.val *ᵥ (A t • l - B t • r) = (A t * (g ⬝ᵥ (J.val *ᵥ l))) • e ∧
    A t * (g ⬝ᵥ (J.val *ᵥ l)) ≠ 0

theorem double_read_forces_fixed [Infinite K] (d : Alg21 K)
    (p l r g e : ProfileCol K) (A B : Form K)
    (hp : A p ≠ 0) (hi : LinearIndependent K ![r,l])
    (hd : R21.Joint.Dense (DoubleRead d p l r g e A B)) :
    ∃ k : K, ∀ t, B t = k * A t := by
  apply proportional A B p hp
  intro hB
  obtain ⟨u,hu,hh⟩ := transverse A B p hp hB
  obtain ⟨b,_,hbr,hbl,_,_⟩ := two_independent_dual_rows r l hi
  rw [dotProduct_comm] at hbr hbl
  apply exclude_normalized d l r g b e hbl hbr A B p u hp hu hB (crossProduct p) hh _ hd
  intro t ht
  obtain ⟨v,J,a,y,h,f,z,he,hp',h1,h2,h3,h4⟩ := ht
  have hne := he.2.2.1.ne_zero (0 : Fin 2)
  exact normalize d t l r g e u _ _ _ J a y h f _ (pair_raw d t v J a y h f z he)
    h1 h2 h3 h4 (cross_along p t h hne hp' ((dotProduct_comm h _).trans he.1))

#print axioms transverse
#print axioms double_read_forces_fixed
end R21.Pole
