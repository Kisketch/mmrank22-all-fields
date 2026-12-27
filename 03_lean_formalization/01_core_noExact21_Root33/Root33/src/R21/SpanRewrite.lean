import R21.Shapes

set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

abbrev Forms (K : Type*) := Mat K → Mat K → K

noncomputable def atom {K : Type*} [Field K] (P Q : Mat K) : Forms K :=
  fun A B => weight P A * weight Q B

theorem weight_sum {K I : Type*} [Field K] (s : Finset I)
    (P : I → Mat K) (c : I → K) (A : Mat K) :
    weight (∑ i ∈ s, c i • P i) A = ∑ i ∈ s, c i * weight (P i) A := by
  simp only [weight, Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

theorem span_rewrite {K : Type*} [Field K] (U V W : Terms K)
    (J : Finset (Fin 21)) (P Q : SevenIndex → Mat K)
    (h : ∀ i ∉ J, atom (U i) (V i) ∈ Submodule.span K (Set.range fun j => atom (P j) (Q j))) :
    ∃ (R : Fin 2 → Fin 3 → Mat K) (T : Mat K), Rewrite U V W J P Q (tests R T) := by
  have hex (i : Fin 21) : ∃ c : SevenIndex → K, i ∉ J →
      ∀ A B, atom (U i) (V i) A B = ∑ j, c j * atom (P j) (Q j) A B := by
    by_cases hi : i ∈ J
    · exact ⟨0,fun hn => (hn hi).elim⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (h i hi)
    refine ⟨c,fun _ A B => ?_⟩
    have he := congrFun (congrFun hc A) B
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he.symm
  choose c hc using hex
  let T (j : SevenIndex) := ∑ i ∈ Jᶜ, c i j • W i
  refine ⟨fun l k => T (.inl (l,k)),T (.inr ()),?_⟩
  have he : tests (fun l k => T (.inl (l,k))) (T (.inr ())) = T := by
    ext j <;> cases j <;> rfl
  rw [he]
  intro A B C
  change (∑ i ∈ Jᶜ, atom (U i) (V i) A B * weight (W i) C) =
    ∑ j, atom (P j) (Q j) A B * weight (T j) C
  simp only [T,weight_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc i (Finset.mem_compl.mp hi),Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem atom_left {K : Type*} [Field K] (P Q R : Mat K) (a b : K) :
    atom (a • P + b • Q) R = a • atom P R + b • atom Q R := by
  funext A B
  simp only [atom,weight,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem atom_right {K : Type*} [Field K] (P Q R : Mat K) (a b : K) :
    atom P (a • Q + b • R) = a • atom P Q + b • atom P R := by
  funext A B
  simp only [atom,weight,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem atom_scalar {K : Type*} [Field K] (P Q : Mat K) (c : K) :
    atom (c • P) Q = c • atom P Q ∧ atom P (c • Q) = c • atom P Q := by
  constructor
  · simpa using atom_left P 0 Q c 0
  · simpa using atom_right P Q 0 c 0

theorem transpose_outer {K : Type*} [Field K] (p q : Vec K) :
    (vecMulVec p q)ᵀ = vecMulVec q p := by ext; simp [vecMulVec,mul_comm]

#print axioms span_rewrite
end R21.Outside
