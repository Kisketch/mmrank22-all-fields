import R21.D0Motion

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair

variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

def singleX : Set p.J := {i | (∃ x, p.readU p.q x i ≠ 0) ∧ i ∉ p.activeY}
def dark : Set p.J := {i | (∀ x, p.readU p.q x i = 0) ∧ i ∉ p.activeY}

theorem single_add : p.singleX.ncard + p.dark.ncard = p.activeYᶜ.ncard := by
  have hd : Disjoint p.singleX p.dark := by
    apply Set.disjoint_left.mpr
    rintro i ⟨⟨x, hx⟩, _⟩ h
    exact hx (h.1 x)
  have he : p.singleX ∪ p.dark = p.activeYᶜ := by
    ext i
    constructor
    · exact fun h => h.elim (fun x => x.2) (fun x => x.2)
    · intro hi
      by_cases h : ∃ x, p.readU p.q x i ≠ 0
      · exact Or.inl ⟨h, hi⟩
      · exact Or.inr ⟨fun x => Classical.byContradiction fun hn => h ⟨x, hn⟩, hi⟩
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), he]

def preX (s : Set p.J) := (p.localE e s).comap (p.readULin p.q)

theorem preX_dim (len : Fintype.card I = 21) (s : Set p.J) :
    finrank K (p.motion e s).ker + 1 ≤ finrank K (p.preX e s) := by
  classical
  have hk : (p.readULin p.q).ker ≤ p.preX e s := by
    intro x hx
    change p.readULin p.q x ∈ p.localE e s
    rw [LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  have hb := finrank_map_add_le_of_le_ker (p.readULin p.q) (p.preX e s)
    (p.readULin p.q).ker hk le_rfl
  have hl : (p.motion e s).ker.map (p.localE e s).subtype ≤ (p.preX e s).map (p.readULin p.q) := by
    rintro _ ⟨w, hw, rfl⟩
    have hz : p.parameter e w.val = 0 := hw
    obtain ⟨x, hx⟩ := p.expandE e (mem_coordinateSection.mp w.property).1
    have z : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
    rw [hz, z, add_zero] at hx
    refine ⟨x, ?_, hx.symm⟩
    change p.readU p.q x ∈ p.localE e s
    rw [← hx]
    exact w.property
  rw [p.kerX len, finrank_span_singleton p.ha] at hb
  have hi := Submodule.finrank_mono hl
  rw [Submodule.finrank_map_subtype_eq] at hi
  exact (Nat.add_le_add_right hi 1).trans hb

theorem preX_image (s : Set p.J) :
    matricesInto (S := Fin 3) (p.preX e s) ≤
      (p.image p.singleX ⊔ p.image s) ⊔ Submodule.span K (d.W '' p.F) := by
  classical
  let A := (p.image p.singleX ⊔ p.image s) ⊔ Submodule.span K (d.W '' p.F)
  obtain ⟨b, hb⟩ := exists_dotProduct_eq_one p.q p.hq
  have hs (x : p.preX e s) (v : Vec K) : vecMulVec v x.val ∈ A := by
    have h := d.exact_formula (vecMulVec p.q x.val) (vecMulVec v b)
    rw [outer_mul, hb, one_smul, Coefficients.evaluate] at h
    rw [h]
    apply Submodule.sum_mem
    intro i _
    by_cases hf : i ∈ p.F
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hf, rfl⟩))
    by_cases hh : i ∈ p.H
    · rw [p.vanishH hh p.q x.val p.orth, zero_mul, zero_smul]
      exact Submodule.zero_mem _
    by_cases hz : trace (d.U i * vecMulVec p.q x.val) = 0
    · rw [hz, zero_mul, zero_smul]
      exact Submodule.zero_mem _
    let j : p.J := ⟨i, fun h => h.elim hf hh⟩
    have hj : j ∈ p.activeYᶜ ∪ s := by
      by_contra hn
      have hw : p.readULin p.q x.val ∈ p.localE e s := x.property
      exact hz ((mem_coordinateSection.mp hw).2 j hn)
    apply Submodule.smul_mem
    apply Submodule.mem_sup_left
    rcases hj with h0 | h1
    · exact Submodule.mem_sup_left (p.memImage p.singleX j ⟨⟨x.val, hz⟩, h0⟩)
    · exact Submodule.mem_sup_right (p.memImage s j h1)
  rintro _ ⟨u, rfl⟩
  have he : rowsInclusion (S := Fin 3) (p.preX e s) u =
      ∑ i, vecMulVec (Pi.single i 1) (u i).val := by
    ext i j
    change (u i).val j = (∑ q, vecMulVec (Pi.single q 1) (u q).val) i j
    simp [Matrix.sum_apply, vecMulVec, Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => hs (u i) _)

theorem pure_bound (len : Fintype.card I = 21) (holes : p.activeYᶜ.ncard = 4)
    (s : Set p.J) :
    3 * finrank K (p.motion e s).ker + p.dark.ncard ≤ 4 + finrank K (p.image s) := by
  classical
  have h1 := Submodule.finrank_mono (p.preX_image e s)
  rw [finrank_matricesInto, Fintype.card_fin] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (p.image p.singleX ⊔ p.image s)
    (Submodule.span K (d.W '' p.F))
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (p.image p.singleX) (p.image s)
  have h4 : finrank K (Submodule.span K (d.W '' p.F)) ≤ 3 :=
    (d.rotate.rotate.finrank_span_coefficients_le_ncard p.F).trans p.left.le
  have h5 : 3 * finrank K (p.preX e s) ≤ (p.singleX.ncard + finrank K (p.image s)) + 3 :=
    h1.trans (((Nat.le_add_right _ _).trans h2.le).trans
      (Nat.add_le_add (((Nat.le_add_right _ _).trans h3.le).trans
        (Nat.add_le_add_right (p.image_le _) _)) h4))
  have h6 := p.preX_dim e len s
  have h7 := p.single_add
  omega

end Kernel21.D0.Pair