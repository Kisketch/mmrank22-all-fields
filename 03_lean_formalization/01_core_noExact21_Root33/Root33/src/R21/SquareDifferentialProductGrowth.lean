import R21.SquareDifferentialLength21
import MMRank.ConductorSupportInjection
set_option autoImplicit false


namespace SquareDifferentialProductGrowth

open Module
open scoped BigOperators

variable {K I : Type*} [Field K] [Fintype I]

private def coordinateCut (V : Submodule K (I → K)) (i : I) : Submodule K (I → K) :=
  V ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker

private theorem finrank_coordinateCut_add_one (V : Submodule K (I → K))
    (i : I) (w : I → K) (hw : w ∈ V) (hwi : w i ≠ 0) :
    finrank K (coordinateCut V i) + 1 = finrank K V := by
  let e := (LinearMap.proj i : (I → K) →ₗ[K] K).comp V.subtype
  have he : Function.Surjective e := by
    intro a
    refine ⟨(a / w i) • (⟨w, hw⟩ : V), ?_⟩
    change a / w i * w i = a
    exact div_mul_cancel₀ a hwi
  have hker : e.ker.map V.subtype = coordinateCut V i := by
    simp [coordinateCut, e, LinearMap.ker_comp]
  have hd := e.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr he, finrank_top, finrank_self,
    ← Submodule.finrank_map_subtype_eq V, hker, add_comm] at hd
  exact hd

/-- The dimension bound on all two-dimensional subspaces propagates by
    cutting with a coordinate on the same ambient label set. -/
theorem growth_from_two_dimensional_bound (M Z : Submodule K (I → K))
    (hM : (1 : I → K) ∈ M)
    (base : ∀ V : Submodule K (I → K), V ≤ Z → finrank K V = 2 →
      5 ≤ finrank K (M * V))
    (hZ : 2 ≤ finrank K Z) : finrank K Z + 3 ≤ finrank K (M * Z) := by
  suffices h : ∀ d : ℕ, ∀ V : Submodule K (I → K), V ≤ Z → finrank K V = d →
      2 ≤ d → d + 3 ≤ finrank K (M * V) by
    exact h (finrank K Z) Z le_rfl rfl hZ
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V hV hd hd₂
    by_cases hEq : d = 2
    · rw [hEq]
      exact base V hV (hd.trans hEq)
    have hne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hd
      omega
    obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨i, hwi⟩ := Function.ne_iff.mp hw₀
    let cut := coordinateCut V i
    have hcut : finrank K cut + 1 = d := (finrank_coordinateCut_add_one V i w hw hwi).trans hd
    have hsub : cut ≤ V := inf_le_left
    have hcutGrowth := ih (finrank K cut) (by omega) cut (hsub.trans hV) rfl (by omega)
    have hwprod : w ∈ M * V := by simpa using Submodule.mul_mem_mul hM hw
    have hpd := finrank_coordinateCut_add_one (M * V) i w hwprod hwi
    have hle : M * cut ≤ coordinateCut (M * V) i := by
      apply Submodule.mul_le.mpr
      intro m hm z hz
      constructor
      · exact Submodule.mul_mem_mul hm (hsub hz)
      · change m i * z i = 0
        have hz0 : z i = 0 := hz.2
        rw [hz0, mul_zero]
    have hpd_le := Submodule.finrank_mono hle
    omega

private def diagonalShift (t : I → K) (ht : ∀ i, t i ≠ 0) : (I → K) ≃ₗ[K] (I → K) :=
  let tUnit : (I → K)ˣ := ⟨t, t⁻¹, by ext i; exact mul_inv_cancel₀ (ht i),
    by ext i; exact inv_mul_cancel₀ (ht i)⟩
  tUnit.mulLeftLinearEquiv K (I → K)

private theorem three_supported_values (L : Submodule K (I → K)) (t x : I → K)
    (hx : x ∈ L) (hx0 : x ≠ 0) (htx : t * x ∈ L)
    (noFiber : ∀ w ∈ L, ∀ a : K, (∀ i, t i ≠ a → w i = 0) → w = 0) :
    ∃ i j k, x i ≠ 0 ∧ x j ≠ 0 ∧ x k ≠ 0 ∧
      t i ≠ t j ∧ t i ≠ t k ∧ t j ≠ t k := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  have hj : ∃ j, x j ≠ 0 ∧ t i ≠ t j := by
    by_contra h
    apply hx0 (noFiber x hx (t i) ?_)
    intro l hl
    by_contra hxl
    exact h ⟨l, hxl, Ne.symm hl⟩
  obtain ⟨j, hj, hij⟩ := hj
  have hk : ∃ k, x k ≠ 0 ∧ t i ≠ t k ∧ t j ≠ t k := by
    by_contra h
    let w := t * x - t j • x
    have hw : w ∈ L := L.sub_mem htx (L.smul_mem (t j) hx)
    have hw0 : w = 0 := noFiber w hw (t i) (by
      intro l hli
      change t l * x l - t j * x l = 0
      by_cases hl : x l = 0
      · rw [hl, mul_zero, mul_zero, sub_self]
      · have hlj : t j = t l := by
          by_contra hlj
          exact h ⟨l, hl, Ne.symm hli, hlj⟩
        rw [hlj, sub_self])
    have hwi := congrFun hw0 i
    change t i * x i - t j * x i = 0 at hwi
    have hmul : (t i - t j) * x i = 0 := by rw [sub_mul, hwi]
    exact (mul_ne_zero (sub_ne_zero.mpr hij) hi) hmul
  obtain ⟨k, hk, hik, hjk⟩ := hk
  exact ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩

omit [Fintype I] in
private theorem powerChain_independent (t x : I → K)
    (i j k : I) (hi : x i ≠ 0) (hj : x j ≠ 0) (hk : x k ≠ 0)
    (hij : t i ≠ t j) (hik : t i ≠ t k) (hjk : t j ≠ t k) :
    LinearIndependent K (fun a : Fin 3 => t ^ a.val * x) := by
  classical
  refine Fintype.linearIndependent_iff.mpr (fun c hc a => ?_)
  have atValue (l : I) (hl : x l ≠ 0) : c 0 + c 1 * t l + c 2 * (t l)^2 = 0 := by
    apply (mul_eq_zero.mp (_ : (c 0 + c 1 * t l + c 2 * (t l)^2) * x l = 0)).resolve_right hl
    have h := congrFun hc l
    simp [Fin.sum_univ_three, Pi.pow_apply] at h
    linear_combination h
  have diff (l m : I) (hxl : x l ≠ 0) (hxm : x m ≠ 0) (hv : t l ≠ t m) :
      c 1 + c 2 * (t l + t m) = 0 := by
    apply (mul_eq_zero.mp (_ : (t l - t m) * (c 1 + c 2 * (t l + t m)) = 0)).resolve_left
      (sub_ne_zero.mpr hv)
    linear_combination atValue l hxl - atValue m hxm
  have c2 : c 2 = 0 := by
    apply (mul_eq_zero.mp (_ : c 2 * (t j - t k) = 0)).resolve_right (sub_ne_zero.mpr hjk)
    linear_combination diff i j hi hj hij - diff i k hi hk hik
  have c1 : c 1 = 0 := by simpa [c2] using diff i j hi hj hij
  have c0 : c 0 = 0 := by simpa [c1, c2] using atValue i hi
  fin_cases a <;> assumption

/-- If the square of a three-dimensional word space has dimension six, an
    invertible diagonal shift with no word supported on a single fiber grows
    the shifted sum to dimension at least five. -/
theorem shifted_growth (L : Submodule K (I → K)) (t : I → K) (ht : ∀ i, t i ≠ 0)
    (hL : finrank K L = 3) (hSquare : finrank K (L * L) = 6)
    (noFiber : ∀ w ∈ L, ∀ a : K, (∀ i, t i ≠ a → w i = 0) → w = 0) :
    5 ≤ finrank K ↥(L ⊔ L.map (diagonalShift t ht).toLinearMap) := by
  classical
  let e := diagonalShift t ht
  by_contra hSmall
  let L₁ := L ⊓ L.comap e.toLinearMap
  have hmap : L₁.map e.toLinearMap = L.map e.toLinearMap ⊓ L :=
    Submodule.map_inf_eq_map_inf_comap.symm
  have hd₁ : 2 ≤ finrank K L₁ := by
    have hd := Submodule.finrank_sup_add_finrank_inf_eq L (L.map e.toLinearMap)
    rw [inf_comm, ← hmap, e.finrank_map_eq, e.finrank_map_eq, hL] at hd
    change ¬ 5 ≤ finrank K ↥(L ⊔ L.map e.toLinearMap) at hSmall
    omega
  have hin : L₁ ⊔ L₁.map e.toLinearMap ≤ L := by
    apply sup_le inf_le_left
    rw [hmap]
    exact inf_le_right
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L₁ (L₁.map e.toLinearMap)
  rw [e.finrank_map_eq] at hd
  have hub := Submodule.finrank_mono hin
  have hne : L₁ ⊓ L₁.map e.toLinearMap ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hd
    omega
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx, hxe⟩ := hw.2
  have hx0 : x ≠ 0 := by
    intro heq
    have : w = 0 := by rw [← hxe, heq, map_zero]
    exact hw₀ this
  have ht₁ : t * x ∈ L₁ := by
    change e.toLinearMap x ∈ L₁
    rw [hxe]
    exact hw.1
  have ht₂ : t * (t * x) ∈ L := ht₁.2
  have hxL : x ∈ L := hx.1
  have htL : t * x ∈ L := ht₁.1
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := three_supported_values L t x hxL hx0 htL noFiber
  let v := fun a : Fin 3 => t ^ a.val * x
  have hspan : Submodule.span K (Set.range v) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      fin_cases a
      · simpa [v] using hxL
      · simpa [v] using htL
      · simpa [v, pow_two, mul_assoc] using ht₂
    · rw [finrank_span_eq_card (powerChain_independent t x i j k hi hj hk hij hik hjk), hL]
      rfl
  let q := fun a : Fin 5 => t ^ a.val * (x * x)
  have hle : L * L ≤ Submodule.span K (Set.range q) := by
    rw [← hspan, Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨a.val + b.val, by omega⟩, ?_⟩
    simp [q, v, pow_add]
    ac_rfl
  have hq : finrank K (Submodule.span K (Set.range q)) ≤ 5 := by
    simpa only [Fintype.card_fin, Set.finrank] using (finrank_range_le_card (R := K) q)
  have hsq_le := Submodule.finrank_mono hle
  omega

open SquareDifferentialGenericFull SquareDifferentialRankBridge

/-- The ratio of two full-support words realizes the diagonal shift for any
    two-dimensional subspace of the second conductor. -/
theorem two_dimensional_growth [IsAlgClosed K] [Infinite K] (M V : Submodule K (I → K))
    (hM : finrank K M = 3) (hV : finrank K V = 2)
    (noZero : ∀ m ∈ M, ∀ z ∈ V, m * z = 0 → m = 0 ∨ z = 0)
    (square : ∀ z ∈ V, z ≠ 0 →
      let L := M.map (labelRestrict (Subtype.val : ↥(conductorSupport z) → I))
      finrank K (L * L) = 6) :
    5 ≤ finrank K (M * V) := by
  classical
  obtain ⟨z₀, hz₀, hfull⟩ := MMRank.exists_mem_support_eq V
  let J := conductorSupport z₀
  have hVne : V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV
    omega
  have hz₀ne : z₀ ≠ 0 := by
    obtain ⟨z, hz, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
    intro hzero
    have h := (hfull i).mpr ⟨z, hz, hi⟩
    exact h (congrFun hzero i)
  have houtside (z : I → K) (hz : z ∈ V) (i : I) (hi : i ∉ J) : z i = 0 := by
    by_contra hzi
    exact hi ((mem_conductorSupport z₀ i).mpr ((hfull i).mpr ⟨z, hz, hzi⟩))
  have haz₀ (j : ↥J) : z₀ j.val ≠ 0 := (mem_conductorSupport z₀ j.val).mp j.property
  let line : Submodule K (I → K) := Submodule.span K ({z₀} : Set (I → K))
  have hnot : ¬ V ≤ line := by
    intro hle
    letI : FiniteDimensional K (I → K) := Module.Finite.of_basis (Pi.basisFun K I)
    have hle' : V ≤ Submodule.span K ({z₀} : Set (I → K)) := hle
    have hd : finrank K (Submodule.span K ({z₀} : Set (I → K))) = 1 :=
      finrank_span_singleton (K := K) (v := z₀) hz₀ne
    have hc : finrank K V ≤ finrank K (Submodule.span K ({z₀} : Set (I → K))) :=
      Submodule.finrank_mono hle'
    omega
  obtain ⟨y, hy, hyline⟩ : ∃ y ∈ V, y ∉ line := by
    by_contra! hall
    exact hnot hall
  let forbidden := fun j : ↥J => -(y j.val) / z₀ j.val
  obtain ⟨b, hb⟩ := (Set.finite_range forbidden).exists_notMem
  let z₁ := y + b • z₀
  have hz₁ : z₁ ∈ V := V.add_mem hy (V.smul_mem b hz₀)
  have haz₁ (j : ↥J) : z₁ j.val ≠ 0 := by
    intro hzero
    apply hb
    refine ⟨j, (div_eq_iff (haz₀ j)).mpr ?_⟩
    change y j.val + b * z₀ j.val = 0 at hzero
    linear_combination -hzero
  have hdiff (a : K) : z₁ - a • z₀ ≠ 0 := by
    intro hzero
    have hcomp := sub_eq_zero.mp hzero
    have hyEq : y = (a - b) • z₀ := by
      funext i
      have h := congrFun hcomp i
      change y i + b * z₀ i = a * z₀ i at h
      change y i = (a - b) * z₀ i
      linear_combination h
    apply hyline
    rw [hyEq]
    exact line.smul_mem _ (Submodule.subset_span (by simp))
  let restrict := labelRestrict (Subtype.val : ↥J → I) (K := K)
  let L := M.map restrict
  have hL : finrank K L = 3 := by
    let f := restrict.comp M.subtype
    have hf : Function.Injective f := by
      intro u v huv
      have hprod : (u.val - v.val) * z₀ = 0 := by
        funext i
        change (u.val i - v.val i) * z₀ i = 0
        by_cases hi : i ∈ J
        · have h := congrFun huv ⟨i, hi⟩
          change u.val i = v.val i at h
          rw [h, sub_self, zero_mul]
        · rw [houtside z₀ hz₀ i hi, mul_zero]
      rcases noZero _ (M.sub_mem u.property v.property) _ hz₀ hprod with h | h
      · exact Subtype.ext (sub_eq_zero.mp h)
      · exact (hz₀ne h).elim
    have h := LinearMap.finrank_range_of_inj hf
    rw [show f = restrict.comp M.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype] at h
    exact h.trans hM
  let t := fun j : ↥J => z₁ j.val / z₀ j.val
  have ht : ∀ j, t j ≠ 0 := fun j => div_ne_zero (haz₁ j) (haz₀ j)
  have noFiber : ∀ w ∈ L, ∀ a : K, (∀ j, t j ≠ a → w j = 0) → w = 0 := by
    rintro w ⟨m, hm, rfl⟩ a hzero
    have hprod : m * (z₁ - a • z₀) = 0 := by
      funext i
      change m i * (z₁ i - a * z₀ i) = 0
      by_cases hi : i ∈ J
      · let j : ↥J := ⟨i, hi⟩
        by_cases ha : t j = a
        · have h := (div_eq_iff (haz₀ j)).mp ha
          change z₁ i = a * z₀ i at h
          rw [h, sub_self, mul_zero]
        · have hm0 := hzero j ha
          change m i = 0 at hm0
          rw [hm0, zero_mul]
      · rw [houtside z₁ hz₁ i hi, houtside z₀ hz₀ i hi, mul_zero, sub_self, mul_zero]
    rcases noZero m hm _ (V.sub_mem hz₁ (V.smul_mem a hz₀)) hprod with hm0 | hz0
    · rw [hm0, map_zero]
    · exact (hdiff a hz0).elim
  let e := diagonalShift t ht
  let normalized := (LinearMap.mulLeft K (fun j : ↥J => (z₀ j.val)⁻¹)).comp restrict
  have hnormal₀ (m : I → K) : normalized (m * z₀) = restrict m := by
    funext j
    change (z₀ j.val)⁻¹ * (m j.val * z₀ j.val) = m j.val
    field_simp [haz₀ j]
  have hnormal₁ (m : I → K) : normalized (m * z₁) = e.toLinearMap (restrict m) := by
    funext j
    change (z₀ j.val)⁻¹ * (m j.val * z₁ j.val) = (z₁ j.val / z₀ j.val) * m j.val
    rw [div_eq_mul_inv]
    ring
  have hin : L ⊔ L.map e.toLinearMap ≤ (M * V).map normalized := by
    apply sup_le
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨m * z₀, Submodule.mul_mem_mul hm hz₀, hnormal₀ m⟩
    · rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨m * z₁, Submodule.mul_mem_mul hm hz₁, hnormal₁ m⟩
  exact (shifted_growth L t ht hL (square z₀ hz₀ hz₀ne) noFiber).trans
    ((Submodule.finrank_mono hin).trans (Submodule.finrank_map_le _ _))

/-- For the actual normalized spaces, the square result gives growth at least
    three whenever the actual second conductor has dimension at least two. -/
theorem actual_second_conductor_growth [IsAlgClosed K] [Infinite K]
    (alg : MMRank.ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (square : SquareDifferentialLength21.SquareFullOnEachSupport alg h) :
    let M := alg.toCoefficients.alphaOn h.F
    let Z := MMRank.conductor (alg.toCoefficients.betaInto h.F) M
    2 ≤ finrank K Z → finrank K Z + 3 ≤ finrank K (M * Z) := by
  let M := alg.toCoefficients.alphaOn h.F
  let B := alg.toCoefficients.betaInto h.F
  let Z := MMRank.conductor B M
  have hF := h.codim_one
  simp only [Fintype.card_fin] at hF
  have hM : finrank K M = 3 := by
    change finrank K (alg.toCoefficients.alphaOn h.F) = 3
    rw [alg.finrank_alphaOn, Fintype.card_fin]
    omega
  have hZB : Z ≤ B := MMRank.conductor_le_of_one_mem B M h.one_mem
  apply growth_from_two_dimensional_bound M Z h.one_mem
  intro V hV hd
  apply two_dimensional_growth M V hM hd
  · intro m hm z hz
    exact h.restricted_nz m hm z (hZB (hV hz))
  · intro z hz hnz
    exact square z (hV hz) hnz

/-- The six-dimensional restricted actual second image bounds the actual
    second conductor, with equality in its product when the conductor is 3-dimensional. -/
theorem actual_second_conductor_dimension_bound [IsAlgClosed K] [Infinite K]
    (alg : MMRank.ExactAlgorithm K (Fin 3) (Fin 3) (Fin 3) I)
    (h : alg.NormalizedHyperplaneCore)
    (square : SquareDifferentialLength21.SquareFullOnEachSupport alg h) :
    let M := alg.toCoefficients.alphaOn h.F
    let B := alg.toCoefficients.betaInto h.F
    let Z := MMRank.conductor B M
    finrank K Z ≤ 3 ∧ (finrank K Z = 3 → M * Z = B) := by
  let M := alg.toCoefficients.alphaOn h.F
  let B := alg.toCoefficients.betaInto h.F
  let Z := MMRank.conductor B M
  change finrank K Z ≤ 3 ∧ (finrank K Z = 3 → M * Z = B)
  have hF := h.codim_one
  simp only [Fintype.card_fin] at hF
  have hB : finrank K B = 6 := by
    change finrank K (alg.toCoefficients.betaInto h.F) = 6
    rw [alg.finrank_betaInto, Fintype.card_fin]
    omega
  have hle : M * Z ≤ B := MMRank.mul_conductor_le M B
  have hbound := Submodule.finrank_mono hle
  have hg := actual_second_conductor_growth alg h square
  change 2 ≤ finrank K Z → finrank K Z + 3 ≤ finrank K (M * Z) at hg
  constructor
  · by_contra hn
    have := hg (by omega)
    omega
  · intro hz
    apply Submodule.eq_of_le_of_finrank_eq hle
    have := hg (by omega)
    omega

end SquareDifferentialProductGrowth
