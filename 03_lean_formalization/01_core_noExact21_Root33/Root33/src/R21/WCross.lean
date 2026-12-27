import R21.WTwenty
set_option autoImplicit false
open MMRank Matrix Module
open scoped Classical
namespace R21.W
variable {K I : Type*} [Field K] [Fintype I]

def Active (D : Submodule K (I → K)) (i : I) := ∃ b ∈ D, b i ≠ 0

noncomputable abbrev Part (M : Submodule K (I → K)) (b : I → K) :=
  M.map (LinearMap.mulRight K b)

def Regular (M D : Submodule K (I → K)) : Prop :=
  ∀ b ∈ D, b ≠ 0 → finrank K (Part M b) = 3

theorem vanish_two (D : Submodule K (I → K)) (hd : 3 ≤ finrank K D) (i j : I) :
    ∃ c ∈ D, c ≠ 0 ∧ c i = 0 ∧ c j = 0 := by
  let f : D →ₗ[K] K × K := {
    toFun := fun x => (x.val i,x.val j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have h := f.finrank_range_add_finrank_ker
  have hp := Submodule.finrank_le f.range
  rw [Module.finrank_prod,Module.finrank_self] at hp
  have hk : f.ker ≠ ⊥ := by intro hz;rw [hz,finrank_bot] at h;omega
  obtain ⟨c,hc,hn⟩ := f.ker.ne_bot_iff.mp hk
  exact ⟨c.val,c.property,fun e => hn (Subtype.ext e),congrArg Prod.fst (LinearMap.mem_ker.mp hc),
    congrArg Prod.snd (LinearMap.mem_ker.mp hc)⟩

theorem cross (M D : Submodule K (I → K)) (h1 : (1 : I → K) ∈ M)
    (hd : finrank K D = 3) (he : finrank K (M * D) = 5) (hr : Regular M D)
    (i j : I) (hj : Active D j) (b : I → K) (hb : b ∈ D) (hi : b i ≠ 0) (hz : b j = 0) :
    ∃ c ∈ D, c ≠ 0 ∧ c i = 0 ∧ c j = 0 ∧
      ∀ m ∈ M, m i = 0 → ∃ n ∈ M, m * b = n * c := by
  obtain ⟨c,hc,hn,hci,hcj⟩ := vanish_two D hd.ge i j
  refine ⟨c,hc,hn,hci,hcj,?_⟩
  let A := Part M b
  let B := Part M c
  have ha : finrank K A = 3 := hr b hb (fun h => hi (congrFun h i))
  have hb' : finrank K B = 3 := hr c hc hn
  have hle (d : I → K) (h : d ∈ D) : Part M d ≤ M * D := by
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mul_mem_mul hx h
  have kill (d : I → K) (k : I) (h : d k = 0) (y : I → K) (hy : y ∈ Part M d) : y k = 0 := by
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    change x k * d k = 0
    rw [h,mul_zero]
  have lt : A ⊔ B < M * D := by
    refine lt_of_le_not_ge (sup_le (hle b hb) (hle c hc)) ?_
    intro hw
    obtain ⟨d,hd',hdj⟩ := hj
    have hm : d ∈ M * D := by simpa using Submodule.mul_mem_mul h1 hd'
    obtain ⟨a,ha',x,hx,hax⟩ := Submodule.mem_sup.mp (hw hm)
    apply hdj
    rw [← hax,Pi.add_apply,kill b j hz a ha',kill c j hcj x hx,zero_add]
  have hlt := Submodule.finrank_lt_finrank_of_lt lt
  have hi' := Submodule.finrank_sup_add_finrank_inf_eq A B
  let Z := A ⊓ (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have hza : Z < A := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hh
    have hm : b ∈ A := ⟨1,h1,one_mul b⟩
    exact hi (hh hm).2
  have hzl := Submodule.finrank_lt_finrank_of_lt hza
  have hsub : A ⊓ B ≤ Z := fun y hy => ⟨hy.1,kill c i hci y hy.2⟩
  have heq : A ⊓ B = Z := Submodule.eq_of_le_of_finrank_eq hsub
    (le_antisymm (Submodule.finrank_mono hsub) (by omega))
  intro m hm hmi
  have hmb : m * b ∈ Z := ⟨⟨m,hm,rfl⟩,show m i * b i = 0 by rw [hmi,zero_mul]⟩
  rw [← heq] at hmb
  obtain ⟨n,hmem,he'⟩ := Submodule.mem_map.mp hmb.2
  exact ⟨n,hmem,he'.symm⟩

end R21.W
