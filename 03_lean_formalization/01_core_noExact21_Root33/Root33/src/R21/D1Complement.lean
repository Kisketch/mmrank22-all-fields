import R21.D0Two

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d)

theorem stable_complement_bound (s : Set p.J) (hs : p.stable s) :
    finrank K (p.image sᶜ) + finrank K (p.image s) ≤ 9 := by
  classical
  have hdis : Disjoint (p.image sᶜ) (p.image s) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    have hk : v - w ∈ p.synth.ker := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    have hcut : coordinateProjection K s (v - w) = v := by
      ext i
      by_cases hi : i ∈ s
      · have hwi : w i = 0 := (mem_coordinateSection.mp hw).2 i (by simpa using hi)
        simp [hi, hwi]
      · have hvi : v i = 0 := (mem_coordinateSection.mp hv).2 i hi
        simp [hi, hvi]
    rw [← he, ← hcut]
    exact LinearMap.mem_ker.mp (hs _ hk)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (p.image sᶜ) (p.image s)
  rw [hdis.eq_bot, finrank_bot, add_zero] at hdim
  have hambient : finrank K (Mat K) = 9 := by simp [Mat, Module.finrank_matrix]
  have htop : p.image sᶜ ⊔ p.image s ≤ (⊤ : Submodule K (Mat K)) := le_top
  have hle := Submodule.finrank_mono htop
  rw [finrank_top, hambient] at hle
  exact hdim.ge.trans hle

theorem lift_error_space (s : Set p.J) (L : Submodule K (p.J → K)) :
    ∃ U : Submodule K (Mat K), p.image sᶜ ≤ U ∧
      finrank K U ≤ finrank K (p.image sᶜ) + finrank K L ∧
      ∀ w, coordinateProjection K s w ∈ L → p.synth w ∈ U := by
  classical
  refine ⟨p.image sᶜ ⊔ L.map p.synth, le_sup_left, ?_, ?_⟩
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq (p.image sᶜ) (L.map p.synth)
    exact ((Nat.le_add_right _ _).trans hdim.le).trans
      (Nat.add_le_add_left (Submodule.finrank_map_le p.synth L) _)
  · intro w hw
    apply Submodule.mem_sup.mpr
    refine ⟨p.synth (coordinateProjection K sᶜ w), ⟨_, ?_, rfl⟩,
      p.synth (coordinateProjection K s w), ⟨_, hw, rfl⟩, ?_⟩
    · exact mem_coordinateSection.mpr ⟨Submodule.mem_top, fun i hi => by simp [hi]⟩
    · rw [add_comm, ← map_add, coordinateProjection_add_compl]

end Kernel21.D0.Pair

#print axioms Kernel21.D0.Pair.stable_complement_bound
#print axioms Kernel21.D0.Pair.lift_error_space
