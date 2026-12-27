import R21.SOrd

set_option autoImplicit false
open Matrix Module MMRank R21.Split R21.Outside
open scoped Classical
universe u
namespace R21.S2.Frame
variable {K : Type u} [Field K] {U V W : Terms K} {d : Config U V W} (f : Frame d)

theorem joint_bound [Infinite K] : f.L = f.N := by
  rcases f.N_dim with h|h
  · exact Submodule.eq_of_le_of_finrank_eq f.subN (f.dims.2.2.trans h.symm)
  have he : f.N = (B d).ker := Submodule.eq_of_le_of_finrank_eq
    (fun _ hv => hv.1) (h.trans f.ker_dim.symm)
  exfalso
  apply f.no_full_split
  intro i k hk
  have hs : ∀ y ∈ (⊤ : Submodule K (Vec K)), ∀ t ∈ f.N, Split.diag f.a y t ∈ f.N := by
    intro y _ t ht
    rw [he]
    exact ht.2 y
  exact Split.project f.a ⊤ f.N hs i k (he.symm ▸ (show k ∈ (B d).ker from hk))

theorem ord_vanish [Infinite K] (i : d.J) (ho : f.Ordinary i) (k : d.J → K)
    (hk : B d k = 0) : k i = 0 := by
  have he : block f.a i k ∈ f.D i := ⟨ho k hk,f.block_mem i k⟩
  rw [f.ord_zero i ho f.joint_bound] at he
  have hx := congrFun (show block f.a i k = 0 from he) i
  simpa [block,cut] using hx

theorem ord_bound [Infinite K] (O : Finset d.J) (ho : ∀ i ∈ O, f.Ordinary i) :
    O.card ≤ 3 := by
  let C : (d.J → K) →ₗ[K] (O → K) := LinearMap.pi fun i => LinearMap.proj i.val
  have cker (k) (hk : B d k = 0) : C k = 0 := by
    funext i
    exact f.ord_vanish i.val (ho i.val i.property) k hk
  obtain ⟨g,hg⟩ := (B d).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr f.surj)
  let T := C.comp g
  have he (k) : T (B d k) = C k := by
    have ht : B d (g (B d k)) = B d k := DFunLike.congr_fun hg (B d k)
    exact sub_eq_zero.mp ((map_sub C _ _).symm.trans
      (cker (g (B d k) - k) (by rw [map_sub,ht,sub_self])))
  have hs : Function.Surjective T := by
    intro b
    let k : d.J → K := fun j => if hj : j ∈ O then b ⟨j,hj⟩ else 0
    refine ⟨B d k,?_⟩
    rw [he]
    funext i
    change k i.val = b i
    simp [k,i.property]
  have hsub : T.range ≤ (rowLine d.s).map T := by
    have hm (y v : Vec K) : T (vecMulVec y v) ∈ (rowLine d.s).map T := by
      have hh := f.p_read v 0 y
      rw [map_zero,add_zero] at hh
      refine ⟨_,hh,?_⟩
      rw [map_sub,he,sub_eq_self]
      funext i
      have hz := f.ord_vanish i.val (ho i.val i.property) (f.P v)
        (f.map_mem d.p v f.xp).1
      change _ * (f.P v) i.val = 0
      rw [hz,mul_zero]
    rintro _ ⟨M,rfl⟩
    rw [column_expansion M,map_sum]
    exact Submodule.sum_mem _ fun i _ => hm _ _
  have hu := (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe,row_dim d.hs] at hu
  exact hu

def Far {U : Terms K} (x : Vec K) : Prop :=
  ∀ y : Vec K, y ≠ 0 → ∀ S : Finset (Fin 21),
    (∀ i ∉ S, form x (U i) y = 0) → 4 ≤ S.card

theorem stable [Infinite K] (hfar : Far (U := U) f.x) :
    ∀ i k, k ∈ f.N → cut f.a ⊤ i k ∈ f.N := by
  rcases exterior_split f.a (B d) with h|h|⟨δ,e,_,_,_,_,_,ho⟩
  · have hn := f.N_dim
    change finrank K f.N + 2 ≤ finrank K (B d).ker at h
    rw [f.ker_dim] at h
    omega
  · exact h
  let O := ordinarySet f.a δ e
  have hb := f.ord_bound O (fun i hi k hk => (ho i (Finset.mem_filter.mp hi).2 k hk).2)
  obtain ⟨y,hy,hδ,he⟩ := common_zero δ (f.a e)
  have hu := hfar y hy (O.image Subtype.val) (by
    intro j hj
    by_cases hm : j ∈ d.J
    · let i : d.J := ⟨j,hm⟩
      have hi : i ∉ O := fun hi => hj (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      have ht : ∀ z ∈ δ.ker, f.a i z = f.a e z := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      have hz := (ht y hδ).trans he
      exact (mul_eq_zero.mp (show (form f.x (U i) f.y)⁻¹ * form f.x (U i) y = 0 from hz)).resolve_left
        (inv_ne_zero (f.on i))
    · change (f.x ᵥ* U j) ⬝ᵥ y = 0
      rw [f.off j hm,zero_dotProduct])
  have := Finset.card_image_le (s := O) (f := Subtype.val)
  omega

end R21.S2.Frame
