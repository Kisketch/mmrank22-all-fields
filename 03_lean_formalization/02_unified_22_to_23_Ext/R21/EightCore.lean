import R21.NoConnected
import R21.W51OpenSetAndZeroActive

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm
open scoped Classical
namespace R21

abbrev ProfileCol (K : Type*) := Fin 3 → K

noncomputable def profile {K : Type*} [Field K] (alg : Alg21 K) (η : ProfileCol K) :
    ℕ × ℕ × ℕ :=
  let F := coordinateHyperplane η
  let M := alg.toCoefficients.alphaOn F
  let D := conductor alg.toCoefficients.gamma.range M
  (finrank K D,finrank K (M * D),finrank K (conductor (alg.toCoefficients.betaInto F) M))

def Eight (t : ℕ × ℕ × ℕ) : Prop :=
  t ∈ [(2,2,1),(2,4,1),(3,3,0),(3,3,1),(3,5,0),(4,4,0),(4,4,1),(5,5,0)]

theorem eight_cases (d e z : ℕ) (hs : 3 ≤ d + z) (ho : d ≤ e) (he : e ≤ 5)
    (hz : z ≤ 1) (hm : 5 ≤ e → z = 0) (hg : e ≠ d + 1) :
    Eight (d,e,z) := by
  simp only [Eight,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

def Reduced (K : Type*) [Field K] [IsAlgClosed K] : Prop :=
  ∀ (alg : Alg21 K) (c : alg.NormalizedHyperplaneCore),
    SquareDifferentialLength21.SquareFullOnEachSupport alg c →
    let M := alg.toCoefficients.alphaOn c.F
    let D := conductor alg.toCoefficients.gamma.range M
    finrank K (conductor (alg.toCoefficients.betaInto c.F) M) ≤ 1 ∧
    finrank K (M * D) ≠ finrank K D + 1

theorem profile_in_eight {K : Type*} [Field K] [IsAlgClosed K] (reduce : Reduced K)
    (alg : Alg21 K) (η : ProfileCol K) (hη : η ≠ 0) (hgen : W72Generic alg η)
    (c : alg.NormalizedHyperplaneCore) (hF : c.F = coordinateHyperplane η)
    (hsq : SquareDifferentialLength21.SquareFullOnEachSupport alg c)
    (he : finrank K (alg.toCoefficients.alphaOn c.F *
      conductor alg.toCoefficients.gamma.range (alg.toCoefficients.alphaOn c.F)) ≤ 5) :
    Eight (profile alg η) := by
  let M := alg.toCoefficients.alphaOn c.F
  let D := conductor alg.toCoefficients.gamma.range M
  let Z := conductor (alg.toCoefficients.betaInto c.F) M
  have hdim : finrank K c.F = Fintype.card (Fin 3) - 1 := by
    have h := c.codim_one
    simp only [Fintype.card_fin] at h ⊢
    omega
  have hsum : 33 ≤ finrank K D + finrank K Z + 2 * (21 - 6) := by
    have hh := alg.restricted_two_conductor_dimension_sum_bound c.F 1
      (by decide) hdim c.one_mem (by decide)
    simpa only [Fintype.card_fin] using hh
  have horder : finrank K D ≤ finrank K (M * D) :=
    (alg.restricted_conductor_saturated_dimensions c.F c.one_mem).1
  have hz : finrank K Z ≤ 1 := (reduce alg c hsq).1
  have hm : 5 ≤ finrank K (M * D) → finrank K Z = 0 := by
    intro h5
    by_contra hn
    have hZ : Z ≠ ⊥ := fun hb => hn (by rw [hb,finrank_bot])
    exact alg.w72_large_e_nonzero_z_impossible rfl η hη hgen
      (hF ▸ c.one_mem) (hF ▸ c.restricted_nz) (by rw [← hF];exact h5) (by rw [← hF];exact hZ)
  unfold profile
  rw [← hF]
  exact eight_cases (finrank K D) (finrank K (M * D)) (finrank K Z)
    (by omega) horder he hz hm (reduce alg c hsq).2

theorem profile_preserved {K : Type*} [Field K]
    (alg : Alg21 K) (η : ProfileCol K) (u : Fin 21 → Kˣ) :
    profile (alg.rescale u) η = profile alg η := by
  obtain ⟨hd,he,hz,_⟩ := alg.normalized_conductor_finrank_rescale_invariant (coordinateHyperplane η) u
  simp only [profile,hd,he,hz]

def UniformEight {K : Type*} [Field K] [IsAlgClosed K] (alg : Alg21 K)
    (p : MvPolynomial (Fin 3) K) : Prop :=
  ∃ t, Eight t ∧ ∀ η : Fin 3 → K, MvPolynomial.eval η p ≠ 0 →
    η ≠ 0 ∧ profile alg η = t ∧
    ∃ (u : Fin 21 → Kˣ) (c : (alg.rescale u).NormalizedHyperplaneCore),
      c.F = coordinateHyperplane η ∧ SquareDifferentialLength21.SquareFullOnEachSupport (alg.rescale u) c

theorem uniform_eight {K : Type*} [Field K] [IsAlgClosed K] (reduce : Reduced K) (alg : Alg21 K) :
    ∃ p, p ≠ 0 ∧ UniformEight alg p := by
  classical
  have hn := alg.nonzeroTerms_of_length_twenty_one rfl rfl rfl rfl
  obtain ⟨d,e,z,_,p,v,hp,_,he,hopen⟩ := alg.open_set_generic_conductor_and_square_of_alg hn rfl
  obtain ⟨q,hq,hqg⟩ := w72_generic_open alg
  have hboth (η : ProfileCol K) (hne : MvPolynomial.eval η (p*q) ≠ 0) :
      η ≠ 0 ∧ profile alg η = (d,e,z) ∧ Eight (profile alg η) ∧
      ∃ (u : Fin 21 → Kˣ) (c : (alg.rescale u).NormalizedHyperplaneCore),
        c.F = coordinateHyperplane η ∧ SquareDifferentialLength21.SquareFullOnEachSupport (alg.rescale u) c := by
    rw [map_mul] at hne
    obtain ⟨hη,_,hu,hc⟩ := hopen η (left_ne_zero_of_mul hne)
    let u := fun i => Units.mk0 _ (hu i)
    obtain ⟨c,hF,_,hsq,hd,he',hz,_⟩ := hc u (fun _ => rfl)
    have hw := (w72_generic_rescale alg u η).mpr (hqg η (right_ne_zero_of_mul hne))
    refine ⟨hη,?_,?_,u,c,hF,hsq⟩
    · rw [← profile_preserved alg η u]
      unfold profile
      dsimp only
      rw [← hF,hd,he',hz]
    · rw [← profile_preserved alg η u]
      exact profile_in_eight reduce (alg.rescale u) η hη hw c hF hsq (he'.le.trans he)
  have hproduct := mul_ne_zero hp hq
  have hex : ∃ η, MvPolynomial.eval η (p*q) ≠ 0 := by
    by_contra! hz'
    exact hproduct (MvPolynomial.funext (by simpa using hz'))
  obtain ⟨η,hη⟩ := hex
  obtain ⟨_,heq,h8,_⟩ := hboth η hη
  refine ⟨p*q,hproduct,(d,e,z),heq ▸ h8,fun y hy => ?_⟩
  obtain ⟨h1,h2,_,h3⟩ := hboth y hy
  exact ⟨h1,h2,h3⟩

theorem simultaneous {K : Type*} [Field K] [IsAlgClosed K] (reduce : Reduced K) (L : List (Alg21 K)) :
    ∃ p, p ≠ 0 ∧ ∀ d ∈ L, UniformEight d p := by
  induction L with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons alg L ih =>
    obtain ⟨p,hp,t,ht,hs⟩ := uniform_eight reduce alg
    obtain ⟨q,hq,hL⟩ := ih
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨t,ht,fun η hη => hs η (fun h0 => hη (by rw [map_mul,h0,zero_mul]))⟩
    · obtain ⟨r,hr,hc⟩ := hL b h
      exact ⟨r,hr,fun η hη => hc η (fun h0 => hη (by rw [map_mul,h0,mul_zero]))⟩

theorem Exact21.six_eight_of_reduced {K : Type*} [Field K] (reduce : Reduced (AlgebraicClosure K)) {U V W : Terms K} (h : Exact21 U V W) :
    let a := h.asAlgorithm
    ∃ p : MvPolynomial (Fin 3) (AlgebraicClosure K), p ≠ 0 ∧
      ∀ d ∈ [a,a.rotate,a.rotate.rotate,a.reflect,a.rotate.reflect,a.rotate.rotate.reflect],
        UniformEight (d.map (algebraMap K (AlgebraicClosure K))) p := by
  intro a
  let L := [a,a.rotate,a.rotate.rotate,a.reflect,a.rotate.reflect,a.rotate.rotate.reflect]
  obtain ⟨p,hp,hL⟩ := simultaneous reduce (L.map fun d => d.map (algebraMap K (AlgebraicClosure K)))
  exact ⟨p,hp,fun d hd => hL _ (List.mem_map.mpr ⟨d,hd,rfl⟩)⟩

#print axioms profile_in_eight
#print axioms Exact21.six_eight_of_reduced
end R21

