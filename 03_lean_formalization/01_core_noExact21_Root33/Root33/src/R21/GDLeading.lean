import R21.GDPoly
set_option autoImplicit false
set_option maxHeartbeats 760000
open Matrix Module
open scoped Classical
namespace R21.GD
variable {K : Type*} [Field K]

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem quadratic_zero [Infinite K] (p q a b c u v : K) (hp : p ≠ 0)
    (h : ∀ t : K, (p+t*q)*(a+t*b+t^2*c) = u+t*v) : c = 0 := by
  obtain ⟨r,hr⟩ : ∃ r : K, r ≠ 0 ∧ r ≠ 1 := by
    obtain ⟨r,hr⟩ := (Set.finite_singleton (1:K)).insert 0 |>.exists_notMem
    exact ⟨r,by simpa using hr⟩
  have e0 := h 0
  have he (t : K) (ht : t ≠ 0) :
      q*a + p*b + t * (p*c + q*b) + t^2*(q*c) = v := by
    apply mul_left_cancel₀ ht
    linear_combination h t - e0
  obtain ⟨s,hs⟩ := (((Set.finite_singleton (1:K)).insert 0).insert r).exists_notMem
  have hs' : s ≠ r ∧ s ≠ 0 ∧ s ≠ 1 := by simpa using hs
  have hlin (t : K) (ht : t ≠ 0) (ht' : t ≠ 1) :
      p*c+q*b + (t+1)*(q*c) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht')
    linear_combination he t ht - he 1 one_ne_zero
  have z : q*c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs'.1)
    linear_combination hlin s hs'.2.1 hs'.2.2 - hlin r hr.1 hr.2
  rcases mul_eq_zero.mp z with e|e
  · have ht := hlin r hr.1 hr.2
    simp only [e,zero_mul,mul_zero,add_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left hp
  exact e

noncomputable def packet (w : I → K) (D R : I → V3 K → K) (m : I → Lin K) (x : V3 K) : K :=
  ∑ i, w i * R i x * m i x * ∏ j ∈ Finset.univ.erase i, D j x

theorem packet_top [Infinite K] (w c : I → K) (D R : I → V3 K → K)
    (m : I → Lin K) (p t : V3 K)
    (hd : ∀ i (k : K), D i (t + k • p) = D i t)
    (hr : ∀ i (k : K), R i (t + k • p) = R i t + k * c i)
    (a b u v : K) (ha : a ≠ 0)
    (h : ∀ k : K, (a + k*b)*packet w D R m (t+k • p) = u+k*v) :
    ∑ i, w i * c i * m i p * ∏ j ∈ Finset.univ.erase i, D j t = 0 := by
  let d := fun i => ∏ j ∈ Finset.univ.erase i, D j t
  let b' := ∑ i, w i * (R i t * m i p + c i * m i t) * d i
  apply quadratic_zero a b (packet w D R m t) b' _ u v ha
  intro k
  rw [← h k]
  congr 1
  unfold packet b'
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [d,hd,hr,map_add,map_smul,smul_eq_mul]
  ring

theorem cancel_top [Infinite K] {P : V3 K → Prop} (hP : Thick P)
    (w c : I → K) (D R : I → V3 K → K) (m : I → Lin K) (p r : V3 K)
    (hd : ∀ i t (k : K), D i (t + k • p) = D i t)
    (hr : ∀ i t (k : K), R i (t + k • p) = R i t + k*c i)
    (hD : ∀ i, Regular (D i)) (hR : ∀ i, Regular (R i))
    (g b : V3 K → K) (hg : Regular g) (hb : Regular b) (hn : ∃ t, g t ≠ 0)
    (hl : ∀ t, ∃ a e : K, ∀ k : K, g (t+k • p) = g t + k*a ∧ b (t+k • p) = b t + k*e)
    (he : ∀ t, P t → g t * packet w D R m t = b t) :
    ∑ i, w i * c i * m i p * ∏ j ∈ Finset.univ.erase i, D j r = 0 := by
  have hreg : Regular (packet w D R m) := by
    unfold packet
    apply Regular.sum
    intro i _
    exact (((Regular.const _).mul (hR i)).mul (Regular.lin (m i))).mul
      (Regular.prod _ D (fun j _ => hD j))
  have hall (t) : g t * packet w D R m t = b t := sub_eq_zero.mp
    (((hg.mul hreg).sub hb).everywhere hP (fun y hy => sub_eq_zero.mpr (he y hy)) t)
  have hreg' : Regular (fun x => ∑ i, w i * c i * m i p * ∏ j ∈ Finset.univ.erase i, D j x) := by
    apply Regular.sum
    intro i _
    exact (Regular.const _).mul (Regular.prod _ D (fun j _ => hD j))
  refine hreg'.everywhere (hg.cut hn hP) ?_ r
  intro t ht
  obtain ⟨a,e,hline⟩ := hl t
  apply packet_top w c D R m p t (fun i => hd i t) (fun i => hr i t) _ a (b t) e ht.2
  intro k
  rw [← (hline k).1,← (hline k).2,hall]

end R21.GD
