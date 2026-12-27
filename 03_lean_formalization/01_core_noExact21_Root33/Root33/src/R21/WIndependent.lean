import R21.WMiss
set_option autoImplicit false
set_option maxHeartbeats 900000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {d : Full K} {η : Col K}

theorem Five.vanish [Infinite K] (h : Five d η) (hp : PureOn d η)
    (hr : finrank K (activeSpan d η) < (G d η).ncard) : Vanish d η := by
  intro i hi T hT z
  obtain ⟨a,ha⟩ := hp.scale i hi z
  suffices hz : d.toCoefficients.physicalContraction η i T = 0 by
    rw [ha,LinearMap.smul_apply,hz,smul_zero]
  by_contra ht
  obtain ⟨X,hX,h0,h2,hk⟩ := h.kill i
  obtain ⟨y,hy,hv,hs⟩ := miss d X h2 _ ht
  let B := mixed d η y
  let A := B ⊓ onLine (L d η) y
  let C := B ⊓ onLine (K ∙ X) y
  have hle : K ∙ X ≤ L d η := by rwa [Submodule.span_singleton_le_iff_mem]
  have hlt : A < C := by
    refine lt_of_le_not_ge ?_ ?_
    · exact fun g hg => ⟨hg.1,fun t hm => hg.2 t (hle hm)⟩
    · intro hca
      have hm : d.toCoefficients.physicalContraction η i ∈ C := by
        refine ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩),?_⟩
        intro t hm
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm
        rw [map_smul,hk,smul_zero]
        exact Submodule.zero_mem _
      exact hv ((hca hm).2 T hT)
  have hab := Submodule.finrank_lt_finrank_of_lt hlt
  have hlo : 19 ≤ finrank K A := h.mix_cost hp y hy
  have hup : finrank K B ≤ 20 := mix_rank hr y
  have hcb : C ≤ B := inf_le_left
  have hc : C = B := Submodule.eq_of_le_of_finrank_eq hcb
    (le_antisymm (Submodule.finrank_mono hcb) (by omega))
  have hz (j : Fin 21) : d.toCoefficients.physicalContraction y j X = 0 := by
    have hj : d.toCoefficients.physicalContraction y j ∈ C := hc.symm ▸ hp.in_mix y j
    exact hs j (hj.2 X (Submodule.mem_span_singleton_self _))
  obtain ⟨b,hb⟩ := exists_dotProduct_eq_one y hy
  have he := d.physicalContraction_reconstruction y X b
  simp only [hz,dotProduct_zero,zero_smul,Finset.sum_const_zero,hb,one_smul] at he
  exact h0 he.symm

theorem Five.rankActive (h : Five d η) : 15 ≤ finrank K (activeSpan d η) := by
  let T := activeSpan d η
  let b := (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 3)).domRestrict (E d η)
  have hin : Function.Injective b := fun _ _ he => Subtype.ext (matrixTracePairing_injective he)
  have hs (v : E d η) (x : Col K) : separableMap b x v ∈ T :=
    d.conductorPhysicalSpace_separable_mem η h.good.1 (G d η)
      (fun w hw i hi => ⟨w,hw,hi⟩) v.val v.property x
  have ht := finrank_le_of_separable_maps_and_line b hin ⊤ T η h.good.1
    (fun v => hs v η) (fun v _ => hs v)
  have he : finrank K (E d η) = 5 := (finrank_conductorPhysicalSpace _ d.gamma_injective _).trans h.dimE
  rw [finrank_top,he,Fintype.card_fin] at ht
  exact ht

theorem Five.independent [IsAlgClosed K] (h : Five d η) (hp : PureOn d η) :
    LinearIndependent K (fun i : G d η => d.toCoefficients.physicalContraction η i.val) := by
  have hd : (G d η).ncard ≤ finrank K (activeSpan d η) := by
    by_contra! hn
    have he := h.fifteen (h.vanish hp hn)
    have hb := h.rankActive
    omega
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.fintypeCard_eq_ncard]
  exact le_antisymm hd (d.toCoefficients.finrank_physicalContractionSpan_le η (G d η))

end R21.W
