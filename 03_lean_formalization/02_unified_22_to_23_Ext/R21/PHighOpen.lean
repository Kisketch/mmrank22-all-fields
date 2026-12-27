import R21.PFlat
import R21.CSlice

set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical

namespace R21.Flat
variable {K : Type*} [Field K]

noncomputable def sample (S : Submodule K (Mat K)) (η : ProfileCol K) :
    S →ₗ[K] ProfileCol K := ((mulVecBilin K K).flip η).comp S.subtype

theorem two_on_basis (S : Submodule K (Mat K)) (h : 4 ≤ finrank K S) :
    ∃ j : Fin 3, 2 ≤ finrank K (sample S (Pi.single j 1)).range := by
  by_contra! hbad
  let f : S →ₗ[K] (∀ j : Fin 3, (sample S (Pi.single j 1)).range) :=
    LinearMap.pi (fun j => (sample S (Pi.single j 1)).rangeRestrict)
  have hi : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    ext i j
    have eq := congrArg Subtype.val (congrFun he j)
    change A.val *ᵥ Pi.single j 1 = B.val *ᵥ Pi.single j 1 at eq
    rw [mulVec_single_one,mulVec_single_one] at eq
    exact congrFun eq i
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hl
  have hh : finrank K S ≤ ∑ _ : Fin 3, 1 :=
    hl.trans (Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (hbad i)))
  simp at hh
  omega

theorem nonparallel (x y : ProfileCol K) (hi : LinearIndependent K ![x,y]) :
    ∃ i j, y i * x j ≠ y j * x i := by
  by_contra! h
  rw [linearIndependent_fin2] at hi
  obtain ⟨k,hk⟩ := exists_smul_of_cross_products_zero y x hi.1
    (fun i j => sub_eq_zero.mpr (h i j))
  exact hi.2 k hk.symm

theorem two_on_open (S : Submodule K (Mat K)) (h : 4 ≤ finrank K S) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧
      ∀ η, MvPolynomial.eval η p ≠ 0 → 2 ≤ finrank K (sample S η).range := by
  obtain ⟨j,hj⟩ := two_on_basis S h
  obtain ⟨x,⟨A,rfl⟩,y,⟨B,rfl⟩,hli⟩ := Pure.independent_in_plane _ hj
  obtain ⟨i,k,hik⟩ := nonparallel _ _ hli
  let p := matrixVectorPolynomial B.val i * matrixVectorPolynomial A.val k -
    matrixVectorPolynomial B.val k * matrixVectorPolynomial A.val i
  have he (η) : MvPolynomial.eval η p = sample S η B i * sample S η A k -
      sample S η B k * sample S η A i := by
    simp only [p,map_sub,map_mul,matrixVectorPolynomial_eval]
    rfl
  have hp : p ≠ 0 := by
    intro hz
    have hx := he (Pi.single j 1)
    rw [hz,map_zero] at hx
    exact hik (sub_eq_zero.mp hx.symm)
  refine ⟨p,hp,?_⟩
  intro η hn
  let a := sample S η A
  let b := sample S η B
  have hne : b i * a k - b k * a i ≠ 0 := by rw [he] at hn; exact hn
  have hi : LinearIndependent K ![a,b] := by
    rw [linearIndependent_fin2]
    refine ⟨?_,?_⟩
    · intro hb
      change b = 0 at hb
      apply hne
      simp [hb]
    · intro r hr
      change r • b = a at hr
      apply hne
      rw [← hr]; simp only [Pi.smul_apply,smul_eq_mul];ring
  have hle : Submodule.span K (Set.range ![a,b]) ≤ (sample S η).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    fin_cases l
    · exact ⟨A,rfl⟩
    · exact ⟨B,rfl⟩
  have hh := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hi,Fintype.card_fin] at hh

theorem high_open (d : Alg21 K) :
    ∃ p : MvPolynomial (Fin 3) K, p ≠ 0 ∧ ∀ η, MvPolynomial.eval η p ≠ 0 →
      finrank K (sample (sliceSpace (highSpan d)) η).ker ≤ 3 := by
  let S := sliceSpace (highSpan d)
  have hu : finrank K S ≤ 5 := by
    have h := dim_sliceSpace (highSpan d)
    have h4 := four_high_span d
    unfold S
    omega
  by_cases h : 4 ≤ finrank K S
  · obtain ⟨p,hp,hp'⟩ := two_on_open S h
    refine ⟨p,hp,?_⟩
    intro η hη
    have h2 := hp' η hη
    have hr := (sample S η).finrank_range_add_finrank_ker
    change finrank K (sample S η).ker ≤ 3
    omega
  exact ⟨1,one_ne_zero,fun η _ => (sample S η).ker.finrank_le.trans (Nat.le_of_not_gt h)⟩

#print axioms two_on_open
#print axioms high_open
end R21.Flat
