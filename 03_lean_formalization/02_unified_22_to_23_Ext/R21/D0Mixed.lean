import R21.D0Losses

set_option autoImplicit false
open Matrix Module MMRank

namespace Kernel21.D0.Pair
variable {K I : Type*} [Field K] [Fintype I] {d : Alg K I} (p : Pair d) (e : p.Frame)

theorem left_nonzero (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) : ∃ a ∈ (p.projection e x y).range, a.1 ≠ 0 := by
  classical
  by_contra! hn
  have hl : (p.leftRead e x y).range ≤ (p.readULin p.q).range := by
    rintro _ ⟨w, rfl⟩
    have hz : p.parameter e w.val.1.val = 0 := hn _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := p.expandE e w.val.1.property
    have h0 : p.readU e.t 0 = 0 := map_zero (p.readULin e.t)
    rw [hz, h0, add_zero] at hu
    exact ⟨u, hu.symm⟩
  have hu := Submodule.finrank_mono hl
  rw [p.rankX len] at hu
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := p.J → K) (p.leftRead e x y)
  have hk := p.left_loss e len allY x y hx
  have hm := (p.match_rank e len x y).1
  omega

theorem right_nonzero (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hy : p.sees y) : ∃ a ∈ (p.projection e x y).range, a.2 ≠ 0 := by
  classical
  by_contra! hn
  have hl : (p.rightRead e x y).range ≤ (p.readVLin p.r).range := by
    rintro _ ⟨w, rfl⟩
    have hz : p.parameterV e w.val.2.val = 0 := hn _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := p.expandG e w.val.2.property
    have h0 : p.readV e.τ 0 = 0 := map_zero (p.readVLin e.τ)
    rw [hz, h0, add_zero] at hu
    exact ⟨u, hu.symm⟩
  have hu := Submodule.finrank_mono hl
  rw [p.rankY len] at hu
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(p.matching e x y))
    (V₂ := p.J → K) (p.rightRead e x y)
  have hk := p.right_loss e len allY x y hy
  have hm := (p.match_rank e len x y).1
  omega

theorem mixed (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    ∃ a ∈ (p.projection e x y).range, a.1 ≠ 0 ∧ a.2 ≠ 0 := by
  obtain ⟨a, ha, ha1⟩ := p.left_nonzero e len allY x y hx
  obtain ⟨b, hb, hb2⟩ := p.right_nonzero e len allY x y hy
  by_cases ha2 : a.2 = 0
  · by_cases hb1 : b.1 = 0
    · exact ⟨a + b, Submodule.add_mem _ ha hb, by simpa [hb1] using ha1, by simpa [ha2] using hb2⟩
    · exact ⟨b, hb, hb1, hb2⟩
  · exact ⟨a, ha, ha1, ha2⟩

def alternateMap (a : Vec K × Vec K) : (Vec K × Vec K) →ₗ[K] Mat K where
  toFun b := vecMulVec b.2 a.1 - vecMulVec a.2 b.1
  map_add' b c := by simp [add_vecMulVec, vecMulVec_add, add_sub_add_comm]
  map_smul' k b := by simp [smul_vecMulVec, vecMulVec_smul, smul_sub]

theorem alternate_line (a : Vec K × Vec K) (ha : a.1 ≠ 0) (ha' : a.2 ≠ 0) :
    (alternateMap a).ker ≤ K ∙ a := by
  intro b hb
  change vecMulVec b.2 a.1 - vecMulVec a.2 b.1 = 0 at hb
  obtain ⟨v, hv⟩ := exists_dotProduct_eq_one a.2 ha'
  have he := sub_eq_zero.mp hb
  have h := congrArg (fun A : Mat K => v ᵥ* A) he
  change v ᵥ* vecMulVec b.2 a.1 = v ᵥ* vecMulVec a.2 b.1 at h
  rw [vecMul_vecMulVec, vecMul_vecMulVec, hv, one_smul] at h
  refine Submodule.mem_span_singleton.mpr ⟨v ⬝ᵥ b.2, Prod.ext h ?_⟩
  change (v ⬝ᵥ b.2) • a.2 = b.2
  have hm : vecMulVec ((v ⬝ᵥ b.2) • a.2) a.1 = vecMulVec b.2 a.1 := by
    rw [smul_vecMulVec, he, ← vecMulVec_smul, h]
  have ht := congrArg Matrix.transpose hm
  rw [transpose_vecMulVec, transpose_vecMulVec] at ht
  exact fixedColumnMap_injective ha ht

theorem proj_bound (len : Fintype.card I = 21) (allY : EveryY K I)
    (x y : Vec K) (hx : p.seesX x) (hy : p.sees y) :
    finrank K (p.projection e x y).range ≤ p.dark.ncard + 1 := by
  classical
  obtain ⟨a, ha, ha1, ha2⟩ := p.mixed e len allY x y hx hy
  let M := (p.projection e x y).range
  let f := alternateMap a
  have hl : M.map f ≤ p.image p.dark := by
    rintro _ ⟨b, hb, rfl⟩
    exact p.alternating e x y hx hy a b ha hb
  have h1 := (Submodule.finrank_mono hl).trans (p.image_le _)
  have h2 := Submodule.finrank_mono ((show M ⊓ f.ker ≤ f.ker from inf_le_right).trans
    (alternate_line a ha1 ha2))
  rw [finrank_span_singleton (show a ≠ 0 from fun h => ha1 (congrArg Prod.fst h))] at h2
  have ht := (f.domRestrict M).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at ht
  exact ht.ge.trans (Nat.add_le_add h1 h2)

end Kernel21.D0.Pair