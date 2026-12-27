import R21.EXAll
set_option autoImplicit false
set_option maxHeartbeats 160000
open MMRank Matrix Module MMRank.ExactAlgorithm
open scoped Classical
namespace R21.W
variable {K : Type*} [Field K]

variable {S : Submodule K (Box K)} {x y : Col K} {f g : Box K → Col K}

def ScalarAt (S : Submodule K (Box K)) (x : Col K) (f : Box K → Col K) : Prop :=
  ∀ T ∈ S, f T ∈ K ∙ x

theorem parallel_link {x y : Col K} (hx : x ≠ 0)
    (h : ∀ a, bracket x y a = 0) : y ∈ K ∙ x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change x j ≠ 0 at hj
  apply Submodule.mem_span_singleton.mpr
  refine ⟨y j / x j,?_⟩
  funext i
  change y j / x j * x i = y i
  rw [div_mul_eq_mul_div,div_eq_iff hj,mul_comm,mul_comm (y i)]
  exact sub_eq_zero.mp (h (i,j))

theorem linked_factor (hx : x ≠ 0) (h : Linked x S f g) (hn : ¬ ScalarAt S x f) :
    ∃ a : K, ∀ T ∈ S, g T - a • f T ∈ K ∙ x := by
  unfold ScalarAt at hn
  push Not at hn
  obtain ⟨U,hU,hu⟩ := hn
  have hex : ∃ a, bracket x (f U) a ≠ 0 := by
    by_contra! h0;exact hu (parallel_link hx h0)
  obtain ⟨a,ha⟩ := hex
  let c := bracket x (g U) a / bracket x (f U) a
  have hc : c * bracket x (f U) a = bracket x (g U) a := div_mul_cancel₀ _ ha
  refine ⟨c,?_⟩
  intro T ht
  apply parallel_link hx
  intro b
  have he := h U hU T ht a b
  have hh : bracket x (g T) b = c * bracket x (f T) b := by
    apply mul_left_cancel₀ ha
    rw [he,← hc];ring
  simp only [bracket,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  linear_combination hh

theorem br_plus (x v w : Col K) (a : PairIx) :
    bracket x (v+w) a = bracket x v a + bracket x w a := by
  simp [bracket];ring

open MvPolynomial
def Poly (f : K → K) : Prop := ∃ p : MvPolynomial Unit K, ∀ x : K, eval (fun _ => x) p = f x

theorem poly_const (a : K) : Poly (fun _ : K => a) := ⟨C a,fun _ => by simp⟩
theorem poly_id (K : Type*) [Field K] : Poly (fun k : K => k) := ⟨X (),fun _ => by simp⟩
theorem Poly.add {f g : K → K} (hf : Poly f) (hg : Poly g) : Poly (fun k => f k + g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun _ => by rw [map_add,ha,hb]⟩
theorem Poly.sub {f g : K → K} (hf : Poly f) (hg : Poly g) : Poly (fun k => f k - g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a-b,fun _ => by rw [map_sub,ha,hb]⟩
theorem Poly.mul {f g : K → K} (hf : Poly f) (hg : Poly g) : Poly (fun k => f k * g k) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a*b,fun _ => by rw [map_mul,ha,hb]⟩

theorem zero_except_zero [Infinite K] {f : K → K} (h : ∀ k, k ≠ 0 → f k = 0)
    (hp : Poly f) : f 0 = 0 := by
  obtain ⟨p,hp⟩ := hp
  have hh : (X () : MvPolynomial Unit K) * p = 0 := by
    apply MvPolynomial.funext
    intro u
    have he : u = fun _ => u () := by funext x;cases x;rfl
    rw [he,map_mul,eval_X,hp,map_zero]
    by_cases hx : u () = 0
    · simp [hx]
    · exact mul_eq_zero.mpr (Or.inr (h _ hx))
  have he := (mul_eq_zero.mp hh).resolve_left (X_ne_zero ())
  rw [← hp,he,map_zero]



theorem linear_dep_all [Infinite K] {A B : Box K →ₗ[K] Box K}
    (h : ∀ t, Linked t S (fun T => A T *ᵥ t) (fun T => B T *ᵥ t))
    (ha : ∀ T ∈ S, A T *ᵥ x = 0) (y : Col K) :
    Linked x S (fun T => A T *ᵥ y) (fun T => B T *ᵥ x) := by
  intro T hT U hU a b
  let w := fun k : K => x + k • y
  have he (k : K) (hk : k ≠ 0) :
      bracket (w k) (A T *ᵥ y) a * bracket (w k) (B U *ᵥ w k) b =
        bracket (w k) (A U *ᵥ y) b * bracket (w k) (B T *ᵥ w k) a := by
    have hm := h (w k) T hT U hU a b
    have hz (D : Box K) (hD : D ∈ S) : A D *ᵥ w k = k • (A D *ᵥ y) := by
      rw [show w k = x + k • y from rfl,mulVec_add,mulVec_smul,ha D hD,zero_add]
    simp only [hz T hT,hz U hU,bracket_smul,mul_assoc] at hm
    exact mul_left_cancel₀ hk hm
  let C := fun k : K => bracket (w k) (A T *ᵥ y) a * bracket (w k) (B U *ᵥ w k) b -
    bracket (w k) (A U *ᵥ y) b * bracket (w k) (B T *ᵥ w k) a
  have hz : C 0 = 0 := by
    apply zero_except_zero
    · exact fun k hk => sub_eq_zero.mpr (he k hk)
    · unfold C w bracket
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_add,mulVec_smul]
      repeat' first | apply poly_id | apply poly_const | apply Poly.add | apply Poly.sub | apply Poly.mul
  simpa [C,w,sub_eq_zero] using hz

end R21.W
