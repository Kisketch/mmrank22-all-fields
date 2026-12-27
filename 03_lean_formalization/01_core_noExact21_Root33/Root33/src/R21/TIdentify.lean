import R21.TRowAligned
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Module MMRank MMRank.ExactAlgorithm R21.Joint R21.Route R21.Flat R21.Pure
open scoped Classical
namespace R21.Pole
variable {K : Type*} [Field K] {d : Alg21 K}

variable {η : ProfileCol K}

def Identifies (d : Alg21 K) (e : PhysicalAtom d.rotate.rotate)
    (t : Fin 21) (G : Set (Fin 21)) (l : ProfileCol K) : Prop :=
  let v := d.V t *ᵥ e.first
  l ≠ 0 ∧ (∀ i ∈ G, l ⬝ᵥ (d.U i *ᵥ v) = 0) ∧
    ∀ r : ProfileCol K, (∀ i ∈ G, r ⬝ᵥ (d.U i *ᵥ v) = 0) → ∃ z : K, r = z • l

theorem identify_row (hn : η ≠ 0) (u : Fin 21 → Kˣ)
    (e : PhysicalAtom d.rotate.rotate) (w : firstD (d.rescale u) η)
    (hfree : ∀ x, input (d.rescale u) η x * w.val = 0 → x = 0)
    (l : ProfileCol K) (t : Fin 21) (s : K) (hs : s ≠ 0)
    (hcmp : ∀ i, w.val i * (l ⬝ᵥ ((d.rescale u).U i *ᵥ (s • (d.V t *ᵥ e.first)))) =
      if i = t then 1 else 0) :
    Identifies d e t {i | w.val i ≠ 0 ∧ i ≠ t} l := by
  obtain ⟨hl,hg,hr⟩ := read_unique hn w hfree l _ t hcmp
  have hiff (i : Fin 21) (r : ProfileCol K) :
      r ⬝ᵥ ((d.rescale u).U i *ᵥ (s • (d.V t *ᵥ e.first))) = 0 ↔
      r ⬝ᵥ (d.U i *ᵥ (d.V t *ᵥ e.first)) = 0 := by
    change r ⬝ᵥ (((↑((u i)⁻¹) : K) • d.U i) *ᵥ _) = 0 ↔ _
    rw [smul_mulVec,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    simp [mul_eq_zero,hs,Units.ne_zero]
  exact ⟨fun he => hl (by rw [he,zero_dotProduct]),fun i hi => (hiff _ _).mp (hg i hi),
    fun r h => hr r (fun i hi => (hiff _ _).mpr (h i hi))⟩

def thirdShift (e : PhysicalAtom d.rotate.rotate) (u : Fin 21 → Kˣ) :
    PhysicalAtom (d.rescale u).rotate.rotate where
  first := e.first
  last := e.last
  first_ne_zero := e.first_ne_zero
  last_ne_zero := e.last_ne_zero
  card_support := e.card_support

def Aligned (d : Alg21 K) (c : PhysicalAtom d.rotate) (e : PhysicalAtom d.rotate.rotate)
    (i j k t : Fin 21) (l : ProfileCol K) (η : ProfileCol K) : Prop :=
  t ∈ e.support ∧ t ≠ k ∧ (d.V t).rank ≤ 1 ∧
    l ⬝ᵥ (d.U i *ᵥ η) = 0 ∧ l ⬝ᵥ (d.U j *ᵥ η) = 0 ∧
    ∃ u J a y h f, StableInput d η u J a y h f ∧ h ⬝ᵥ c.first = 0 ∧
      (∃ r : K, r ≠ 0 ∧ J.val *ᵥ l = r • e.first) ∧
      d.U i *ᵥ η ∈ Submodule.span K {y} ∧
      d.V i *ᵥ (J.val *ᵥ a) ≠ 0 ∧ a ⬝ᵥ (d.U j *ᵥ η) ≠ 0 ∧
      a ⬝ᵥ (d.U t *ᵥ η) = 0 ∧ d.V t *ᵥ (J.val *ᵥ a) = 0

#print axioms identify_row
end R21.Pole
