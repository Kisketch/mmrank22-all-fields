import R21.MixedLift
import R21.Rewrite
import R21.Tests
import R21.Short

set_option autoImplicit false
open Matrix Module R21.Split
open scoped Classical
namespace R21.Outside.Stage

def PlaneBound (K : Type*) [Field K] : Prop :=
  ∀ (U V W : Terms K), Exact21 U V W → ∀ x : Vec K, x ≠ 0 →
    14 ≤ (Finset.univ.filter fun i => x ᵥ* U i ≠ 0).card

theorem card_contract {K : Type*} [Field K] (hglobal : PlaneBound K)
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (a : Vec K →ₗ[K] K) (ha : a ≠ 0) :
    (Finset.univ.filter fun j : J => contract a (V j) = 0).card ≤ 7 := by
  let p : Vec K := fun i => a (Pi.single i 1)
  have he (v : Vec K) : a v = p ⬝ᵥ v := by
    have hv : v = ∑ i, v i • (Pi.single i 1 : Vec K) := by
      ext; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [hv,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have hp : p ≠ 0 := by
    intro hzero
    apply ha
    apply LinearMap.ext
    intro v
    rw [he,hzero,zero_dotProduct]; rfl
  have hm (i : Fin 21) : contract a (V i) = p ᵥ* V i := funext fun j => he (fun r => V i r j)
  let s := Finset.univ.filter fun j : J => contract a (V j) = 0
  let t := Finset.univ.filter fun j : Fin 21 => p ᵥ* V j ≠ 0
  have hn : 14 ≤ t.card := hglobal V W U h.cyclic p hp
  have hsub : s.image Subtype.val ⊆ tᶜ := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hz := (Finset.mem_filter.mp hk).2
    rw [hm] at hz
    simp [t,hz]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_compl,
    Fintype.card_fin] at hle
  change s.card ≤ 7
  omega

theorem bounds_of_reads {K : Type*} [Field K] (hglobal : PlaneBound K) (U V W : Terms K) (h : Exact21 U V W)
    (J : Finset (Fin 21)) (x z y₀ : Vec K) (hz : x ⬝ᵥ z = 1)
    (hoff : ∀ i ∉ J, x ᵥ* U i = 0) (hon : ∀ j : J, form x (U j) y₀ ≠ 0)
    (hj : J.card = 14) (ht : finrank K ((readout J U W x y₀).comp (rows x).ker.subtype).ker = 2) :
    let a := alpha J U x y₀
    let L := (readout J U W x y₀).comp (rows x).ker.subtype
    (∀ i, finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) ≤ 1) →
    (∀ i, 0 < finrank K ↥(L.range ⊓ supportedOn (stableGroup a i)) →
      3 ≤ finrank K ((synth J V).comp (block a i)).range) → LocalBounds U V W J x := by
  intro a L hl hr
  have hx : x ≠ 0 := by intro he; rw [he,zero_dotProduct] at hz; exact zero_ne_one hz
  refine ⟨z,y₀,hz,hoff,hon,hj,ht,fun U' V' W' h' => hglobal U' V' W' h' x hx,
    fun i => (h.all_nonzero i).2.1,fun i => card_contract hglobal U V W h J (a i) ?_,hl,hr⟩
  have hb : a i y₀ = 1 := inv_mul_cancel₀ (hon i)
  intro he; rw [he] at hb; exact zero_ne_one hb



theorem normalize_actual {K : Type*} [Field K] [Infinite K] (U : Terms K)
    (J : Finset (Fin 21)) (x : Vec K) (hJ : ∀ j : J, x ᵥ* U j ≠ 0) :
    ∃ y₀ : Vec K, ∀ j : J, form x (U j) y₀ ≠ 0 := by
  let a : J → Dual K (Vec K) := fun j => form x (U j)
  have h (j : J) : ∃ y ∈ (⊤ : Submodule K (Vec K)), a j y ≠ 0 := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp (hJ j)
    refine ⟨Pi.single t (1 : K),Submodule.mem_top, ?_⟩
    change (x ᵥ* U j) ⬝ᵥ Pi.single t (1 : K) ≠ 0
    simpa [dotProduct,Pi.single_apply,mul_ite] using ht
  obtain ⟨y,_,hy⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ a h
  exact ⟨y,hy⟩

theorem physical_local_bounds {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K)
    (U V W : Terms K) (h : Exact21 U V W) (J : Finset (Fin 21))
    (x : Vec K) (hx : x ≠ 0) (hJ : ∀ j, j ∈ J ↔ x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (C : Fin 2 → Mat K) (hli : LinearIndependent K C)
    (hs : ∀ b, ∀ j : J, Matrix.trace (W j * C b) = 0)
    (hlocal : ∀ y₀ : Vec K, (∀ j : J, form x (U j) y₀ ≠ 0) →
      let a := alpha J U x y₀
      let L := (readout J U W x y₀).comp (rows x).ker.subtype
      ∀ i, let l := finrank K ↥(L.range ⊓ supportedOn (stableGroup a i))
           l ≤ 1 ∧ (0 < l → 3 ≤ finrank K ((synth J V).comp (block a i)).range)) :
    LocalBounds U V W J x := by
  have hj : J.card = 14 := by
    rw [Finset.card_compl,Fintype.card_fin] at hseven
    omega
  obtain ⟨y₀,hon⟩ := normalize_actual U J x (fun j => (hJ j).mp j.property)
  have hoff : ∀ i ∉ J, x ᵥ* U i = 0 := fun i hi => by
    by_contra he
    exact hi ((hJ i).mpr he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let z := (Pi.single i (x i)⁻¹ : Vec K)
  have hz : x ⬝ᵥ z = 1 := by
    change x i ≠ 0 at hi
    simp [z,dotProduct,Pi.single_apply,mul_ite,hi]
  exact bounds_of_reads hglobal U V W h J x z y₀ hz hoff hon hj
    (rank_of_two_tests U V W h J x y₀ hoff hon hj C hli hs)
    (fun i => (hlocal y₀ hon i).1) (fun i => (hlocal y₀ hon i).2)



theorem basis_tests {K : Type*} [Field K] (c : Chart K) :
    LinearIndependent K (fun j => vecMulVec (c.e j) (c.s j)) := by
  have hne (j : Fin 2) : c.e j ≠ 0 := by
    obtain ⟨A,h0,h1⟩ := c.pair (fun _ => 1) (fun _ => 1)
    intro he
    have h : A *ᵥ c.e j = (fun _ => 1) := by fin_cases j <;> assumption
    rw [he,Matrix.mulVec_zero] at h
    exact zero_ne_one (congrFun h 0)
  rw [Fintype.linearIndependent_iff]
  intro d hd j
  have hh := congrArg (fun M : Mat K => M *ᵥ c.t j) hd
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,outer_at,c.right,ite_smul,one_smul,
    zero_smul,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.zero_mulVec] at hh
  exact (smul_eq_zero.mp hh).resolve_right (hne j)

theorem mixed_bounds {K : Type*} [Field K] [Infinite K] (hglobal : PlaneBound K) (U V W : Terms K)
    (h : Exact21 U V W) (J : Finset (Fin 21)) (c : Chart K)
    (hx : c.x ≠ 0) (hJ : ∀ j, j ∈ J ↔ c.x ᵥ* U j ≠ 0)
    (hseven : Jᶜ.card = 7)
    (hs : ∀ b, ∀ j : J, Matrix.trace (W j * vecMulVec (c.e b) (c.s b)) = 0)
    (hg : ∀ j ∉ J, V j *ᵥ c.z = 0) (hout : ∀ j : J, V j *ᵥ c.z ≠ 0)
    (R : Fin 2 → Fin 3 → Mat K) (T Vstar : Mat K)
    (u : Fin 2 → Fin 3 → Vec K →ₗ[K] K) (v : Fin 2 → Fin 3 → Vec K)
    (f : Fin 2 → Vec K →ₗ[K] K) (r : Fin 2 → Vec K)
    (hexp : MixedExpansion U V W J c.e c.s R T Vstar u v f)
    (hstar : Vstar = vecMulVec (r 0) (c.s 0) + vecMulVec (r 1) (c.s 1))
    (hf : f 1 ≠ 0) : LocalBounds U V W J c.x := by
  apply physical_local_bounds hglobal U V W h J c.x hx hJ hseven _ (basis_tests c) hs
  intro y₀ hon a L i
  have hj : J.card = 14 := by
    rw [Finset.card_compl,Fintype.card_fin] at hseven
    omega
  have hoff : ∀ i ∉ J, c.x ᵥ* U i = 0 :=
    fun i hi => Classical.byContradiction fun hn => hi ((hJ i).mpr hn)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  change c.x p ≠ 0 at hp
  let z := (Pi.single p (c.x p)⁻¹ : Vec K)
  have hz : c.x ⬝ᵥ z = 1 := by simp [z,dotProduct,Pi.single_apply,mul_ite,hp]
  have ht := rank_of_two_tests U V W h J c.x y₀ hoff hon hj _ (basis_tests c) hs
  obtain ⟨_,_,hl4,hle,hd⟩ := exterior_dimensions U V W h J c.x z y₀ hz hoff hon hj ht
  have hbase : ∀ j, a j y₀ = 1 := fun j => inv_mul_cancel₀ (hon j)
  have hread : ∀ t : Vec K, ∃ k, ∀ y, synth J V (Split.diag a y k) = vecMulVec y t := by
    intro t
    obtain ⟨C,rfl⟩ := rows_surj c.x z hz t
    exact ⟨_,exterior_identity U V W h J c.x y₀ hoff hon C⟩
  have ha : a i ≠ 0 := fun h0 =>
    zero_ne_one (show (0 : K) = 1 by simpa [h0] using hbase i)
  refine lifts_give_bounds J V a i y₀ hbase hread hj L.range hle hl4 ?_
    (card_contract hglobal U V W h J (a i) ha) ?_
  · change finrank K (joint a (synth J V)) = 4 ∨ finrank K (joint a (synth J V)) = 5 at hd
    omega
  · exact mixed_lift_data U V W h J c y₀ hon i R T Vstar u v f r hexp hstar hf hg hout hs


#print axioms mixed_bounds
end R21.Outside.Stage
