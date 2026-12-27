import R21.COutside

set_option autoImplicit false
open Matrix Module MMRank Kernel21.C
open scoped BigOperators
universe u
namespace R21

variable {K : Type u} [Field K] {U V W : Terms K}
  {J : Finset (Fin 21)} {D : Submodule K (Mat K)}

def readAll (X : Fin 5 → Mat K) (U W : Terms K) (J : Finset (Fin 21)) :
    Three K →ₗ[K] (J → Fin 10 → K) :=
  LinearMap.pi fun i => (wedgeTwo (weights X (U i))).comp (readCopy (W i))

def axisMap (K : Type u) [Field K] (s : Fin 10) (b : Fin 3) :
    (Fin 3 → K) →ₗ[K] Three K where
  toFun y := ∑ a, y a • testAxis K s a b
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c y; simp [smul_smul,Finset.smul_sum]

theorem read_axisMap (W : Mat K) (s : Fin 10) (b : Fin 3) (y : Fin 3 → K) (t : Fin 10) :
    readCopy W (axisMap K s b y) t = if t = s then y ⬝ᵥ W.transpose b else 0 := by
  change readCopy W (∑ a, y a • testAxis K s a b) t = _
  rw [map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,read_testAxis]
  by_cases ht : t = s <;> simp [ht,dotProduct]

theorem readAll_kernel (X : Fin 5 → Mat K) (U W : Terms K) (J : Finset (Fin 21))
    (s : Fin 10) (b : Fin 3) (y : Fin 3 → K)
    (he : readAll X U W J (axisMap K s b y) = 0)
    (i : Fin 21) (hi : i ∈ J) (k : Fin 5) (hk : Outside s k) :
    trace (U i * X k) * (y ⬝ᵥ (W i).transpose b) = 0 := by
  obtain ⟨t,ht⟩ := outside_face s k hk.1 hk.2
  have e := congrFun (congrFun he (⟨i,hi⟩ : J)) t
  change wedgeTwo (weights X (U i)) (readCopy (W i) (axisMap K s b y)) t = 0 at e
  obtain ⟨h1,h2,h3⟩ := faces_disjoint t
  simp only [wedgeTwo, LinearMap.coe_mk, AddHom.coe_mk, read_axisMap, weights] at e
  rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [Ne.symm h1,Ne.symm h2] using e
  · simpa [h1, Ne.symm h3] using e
  · simpa [h2,h3] using e

theorem SliceCover.right_margin (h : SliceCover U V W D J)
    (X : Fin 5 → Mat K) (hX : ∀ k, X k ∈ D) (hc : J.card = 13)
    (s : Fin 10) (b : Fin 3) (hz : ∀ k, Outside s k → ∀ d, X k d b = 0)
    (hd : 3 ≤ finrank K (offSpace X s)) (hp : 2 ≤ finrank K (axisImage X b)) :
    2 ≤ finrank K ((triplicate (flat X)).ker.map (readAll X U W J)) := by
  classical
  let T := J.filter fun i => ∃ k, Outside s k ∧ trace (U i * X k) ≠ 0
  have ht : T ⊆ J := Finset.filter_subset _ _
  have h2 := h.outside_two X hX hc s b hz hd hp T ht (by
    intro i hi hn k hk
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hi,k,hk,hne⟩))
  let g := (readAll X U W J).comp (axisMap K s b)
  have hk : g.ker ≤ coordinateOrthogonal (columnSpanAt W T b) := by
    intro y hy
    change columnSpanAt W T b ≤ ((dotProductBilin K K).flip y).ker
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨hi,k,ho,hn⟩ := Finset.mem_filter.mp i.property
    have he := readAll_kernel X U W J s b y hy _ hi k ho
    change (W i).transpose b ⬝ᵥ y = 0
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp he).resolve_left hn
  have hl := Submodule.finrank_mono hk
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hl
  have he := g.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  have hm : g.range ≤ (triplicate (flat X)).ker.map (readAll X U W J) := by
    rintro _ ⟨y,rfl⟩
    refine ⟨axisMap K s b y,?_,rfl⟩
    change triplicate (flat X) (∑ a, y a • testAxis K s a b) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [map_smul,flat_testAxis X s a b hz,smul_zero]
  exact le_trans (by omega : 2 ≤ finrank K g.range) (Submodule.finrank_mono hm)

end R21
