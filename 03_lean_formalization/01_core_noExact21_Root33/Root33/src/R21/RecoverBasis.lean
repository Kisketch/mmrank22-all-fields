import R21.TwoAxisEnd
set_option autoImplicit false
open Matrix Module
open scoped Classical
namespace R21.Outside

theorem basis_of_recovery {K : Type*} [Field K] (u v : Fin 3 → Vec K)
    (h : ∀ y : Vec K, y = ∑ k, (u k ⬝ᵥ y) • v k) :
    ∃ p q : Basis (Fin 3) K (Vec K),
      (∀ i, p i = u i) ∧ (∀ i, q i = v i) ∧
      ∀ i j, p i ⬝ᵥ q j = if i = j then 1 else 0 := by
  let F := Fintype.linearCombination K v
  let G := LinearMap.pi (fun k => evalRow (u k))
  have hfg (y : Vec K) : F (G y) = y := by
    rw [show F = Fintype.linearCombination K v from rfl,Fintype.linearCombination_apply]
    exact (h y).symm
  have hsur : Function.Surjective F := fun y => ⟨_,hfg y⟩
  have hinj : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsur
  have hd (i j : Fin 3) : u i ⬝ᵥ v j = if i = j then 1 else 0 := by
    have he : G (v j) = Pi.single j 1 := by
      apply hinj
      rw [hfg]
      simp [F,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
    have hi := congrFun he i
    rw [show u i ⬝ᵥ v j = (Pi.single j 1 : Vec K) i from hi]
    simp [Pi.single_apply]
  have hli (a b : Fin 3 → Vec K)
      (ht : ∀ i j, a i ⬝ᵥ b j = if i = j then 1 else 0) :
      LinearIndependent K a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hp := congrArg (fun w => w ⬝ᵥ b j) hc
    simpa [sum_dotProduct,smul_dotProduct,ht,mul_ite] using hp
  have hu := hli u v hd
  have hv := hli v u (by
    intro i j; rw [dotProduct_comm,hd]; simp [eq_comm])
  have htop (a : Fin 3 → Vec K) (hi : LinearIndependent K a) :
      ⊤ ≤ Submodule.span K (Set.range a) := by
    apply le_of_eq
    symm
    exact Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hi,finrank_fintype_fun_eq_card])
  refine ⟨Basis.mk hu (htop u hu), Basis.mk hv (htop v hv),?_,?_,?_⟩
  · intro i; rw [Basis.mk_apply]
  · intro i; rw [Basis.mk_apply]
  · intro i j; rw [Basis.mk_apply,Basis.mk_apply,hd]

theorem normalize_one {K : Type*} [Field K] (u v : Fin 3 → Vec K) (a : Fin 3 → K)
    (h : ∀ y : Vec K, y = ∑ k, ((u k ⬝ᵥ y) * a k) • v k) :
    ∃ p q : Basis (Fin 3) K (Vec K),
      (∀ i, p i = a i • u i) ∧ (∀ i, q i = v i) ∧
      (∀ i j, p i ⬝ᵥ q j = if i = j then 1 else 0) ∧ ∀ i, a i ≠ 0 := by
  have he (y : Vec K) : y = ∑ k, ((a k • u k) ⬝ᵥ y) • v k := by
    refine (h y).trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [smul_dotProduct,smul_eq_mul,mul_comm]
  obtain ⟨p,q,hp,hq,hd⟩ := basis_of_recovery (fun i => a i • u i) v he
  exact ⟨p,q,hp,hq,hd,fun i hi => p.ne_zero i (by rw [hp,hi,zero_smul])⟩

#print axioms normalize_one
end R21.Outside
