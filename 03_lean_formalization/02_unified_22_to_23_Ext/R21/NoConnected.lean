import R21.DoubleCase

set_option autoImplicit false
open Matrix Module MMRank MMRank.ExactAlgorithm D4R21
open scoped Classical
namespace R21.Outside

theorem swap_pair {K : Type*} [Field K] (x y : Vec K)
    (h : LinearIndependent K ![x,y]) : LinearIndependent K ![y,x] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b he
  exact (h b a (by rw [add_comm]; exact he)).symm

set_option maxHeartbeats 1800000 in
theorem no_compression {K : Type*} [Field K] [Infinite K]
    (alg : Alg21 K) (hs : SevenCompression alg) : False := by
  obtain ⟨F,G,x,y,r,s,u,v,f,g,l,h7,hG,hxy,hF,hux,huy,hvx,hvy,hrs,hL,hT,hz,hrel,
    hcov,hm,hp,hq,hf,hg,hsupp,hpz,hqz,hcard,hX,hY,hspan,h2,hP,hQ,h3⟩ := hs
  let a := fun i : G => alg.toCoefficients.gamma (vecMulVec x r) i.val
  let b := fun i : G => alg.toCoefficients.gamma (vecMulVec y s) i.val
  let p := fun i : G => u ᵥ* alg.U i.val
  let q := fun i : G => v ᵥ* alg.U i.val
  let P := {i | a i ≠ 0 ∧ b i = 0}
  let Q := {i | b i ≠ 0 ∧ a i = 0}
  let M := {i | a i ≠ 0 ∧ b i ≠ 0}
  let V := fun i : G => alg.V i.val
  let X := ∑ i, (l i * (a i / b i)) • V i
  let Y := ∑ i, (l i * (b i / a i)) • V i
  have hA : vecMulVec x r ∈ alg.toCoefficients.supportedTests G := by
    rw [hT]; exact Submodule.subset_span (by simp)
  have hB : vecMulVec y s ∈ alg.toCoefficients.supportedTests G := by
    rw [hT]; exact Submodule.subset_span (by simp)
  have ht (i : Fin 21) (hi : i ∉ G) :
      Matrix.trace (alg.W i * vecMulVec x r) = 0 ∧ Matrix.trace (alg.W i * vecMulVec y s) = 0 :=
    ⟨(alg.toCoefficients.mem_supportedTests _ _).mp hA i hi,
     (alg.toCoefficients.mem_supportedTests _ _).mp hB i hi⟩
  have hu (i : G) : alg.U i = vecMulVec x (p i) + vecMulVec y (q i) := by
    have hmem : (alg.U i).transpose ∈ matricesInto (S := Fin 3) F :=
      (show i.val ∈ {j | (alg.U j).transpose ∈ matricesInto (S := Fin 3) F} from hG ▸ i.property)
    exact matrix_eq_two_row_vecMulVec F x y u v hF.le hux huy hvx hvy _ hmem
  have hex : Exact21 alg.U alg.V alg.W := alg.exact_formula
  change (M.ncard = 3 ∧ P.ncard = 2 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 3 ∧ Q.ncard = 2) ∨
    (M.ncard = 2 ∧ P.ncard = 2 ∧ Q.ncard = 3) at hcard
  rcases hcard with ⟨hm3,hp2,hq2⟩|⟨hm2,hp3,hq2⟩|⟨hm2,hp2,hq3⟩
  · exact triple_case alg.U alg.V alg.W hex G h7 x y r s f g hxy hrs hf hg p q hu ht
      a b l hcov hrel hp hq hpz hqz hsupp (h3 hm3).2 hm3 hp2 hq2 hX hY
      (hP hp2).1 (hQ hq2).1 (hP hp2).2 (hQ hq2).2 hspan
  · have hgen : ∀ w : Vec K, vecMulVec w r ∈ Submodule.span K (insert X (V '' P)) := by
      apply axis_compress a b l p f r V hp
      intro w
      have he := alg.supported_test_projection_formula G _ hA u w
      rw [vecMul_vecMulVec,hux,one_smul] at he
      exact he
    exact double_case alg.U alg.V alg.W hex G h7 x y r s f g hxy hrs p q hu ht
      a b l hcov hp hq hpz hqz X Y hgen hp3 hq2 hX hY (hQ hq2).1 (hQ hq2).2
      (h2 hm2).1 (h2 hm2).2
  · have hgen : ∀ w : Vec K, vecMulVec w s ∈ Submodule.span K (insert Y (V '' Q)) := by
      apply axis_compress b a l q g s V hq
      intro w
      have he := alg.supported_test_projection_formula G _ hB v w
      rw [vecMul_vecMulVec,hvy,one_smul] at he
      exact he
    have hswap : {i | b i ≠ 0 ∧ a i ≠ 0} = M := by ext; exact and_comm
    apply double_case alg.U alg.V alg.W hex G h7 y x s r g f
      (swap_pair x y hxy) (swap_pair r s hrs) q p
      (fun i => (hu i).trans (add_comm _ _)) (fun i hi => (ht i hi).symm)
      b a l (fun i => (hcov i).symm) hq hp hqz hpz Y X hgen hq3 hp2 hY hX
      (hP hp2).1 (hP hp2).2
    · rw [hswap];exact (h2 hm2).2
    · rw [hswap];exact (h2 hm2).1

theorem no_connected_seven {K : Type*} [Field K] [IsAlgClosed K]
    (alg : Alg21 K) (core : alg.NormalizedHyperplaneCore) :
    ¬ alg.ConnectedSeven21 core := by
  intro h
  exact no_compression alg (compression_of_pattern alg (seven_axis_pattern_of_connected alg rfl core h))

#print axioms no_compression
#print axioms no_connected_seven
end R21.Outside
