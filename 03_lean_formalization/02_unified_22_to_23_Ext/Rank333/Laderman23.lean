/-
Rank333/Laderman23.lean
Formal verification in pure Lean 4.36.0 that Laderman's 23-product bilinear
scheme computes 3x3 matrix multiplication over every commutative ring K.
Standalone pure Lean 4 proof using only standard foundational axioms.
-/

namespace Rank333
universe u

class CommRing (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_neg_cancel : ∀ a : K, add a (neg a) = zero
  add_comm : ∀ a b : K, add a b = add b a
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)

section RingLemmas

variable {K : Type u} [CommRing K]

theorem add_zero_r (a : K) : CommRing.add a CommRing.zero = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem neg_add_cancel_r (a : K) : CommRing.add (CommRing.neg a) a = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_neg_cancel]

theorem mul_one_r (a : K) : CommRing.mul a CommRing.one = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib_r (a b c : K) :
    CommRing.mul (CommRing.add a b) c = CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem mul_zero_r (a : K) : CommRing.mul a CommRing.zero = CommRing.zero := by
  have h : CommRing.add (CommRing.mul a CommRing.zero) (CommRing.mul a CommRing.zero) =
           CommRing.add (CommRing.mul a CommRing.zero) CommRing.zero := by
    rw [← CommRing.left_distrib, CommRing.zero_add, add_zero_r]
  have h2 := congrArg (fun x => CommRing.add (CommRing.neg (CommRing.mul a CommRing.zero)) x) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, neg_add_cancel_r,
      CommRing.zero_add, CommRing.zero_add] at h2
  exact h2

theorem zero_mul_r (a : K) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero_r]

theorem neg_eq_neg_one_mul (a : K) : CommRing.neg a = CommRing.mul (CommRing.neg CommRing.one) a := by
  have h : CommRing.add a (CommRing.mul (CommRing.neg CommRing.one) a) = CommRing.zero := by
    calc CommRing.add a (CommRing.mul (CommRing.neg CommRing.one) a)
        = CommRing.add (CommRing.mul CommRing.one a) (CommRing.mul (CommRing.neg CommRing.one) a) := by
            rw [CommRing.one_mul]
      _ = CommRing.mul (CommRing.add CommRing.one (CommRing.neg CommRing.one)) a := by
            rw [← right_distrib_r]
      _ = CommRing.mul CommRing.zero a := by rw [CommRing.add_neg_cancel]
      _ = CommRing.zero := zero_mul_r a
  have h2 := congrArg (fun x => CommRing.add (CommRing.neg a) x) h
  rw [← CommRing.add_assoc, neg_add_cancel_r, CommRing.zero_add, add_zero_r] at h2
  exact h2.symm

theorem neg_add_r (a b : K) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  rw [neg_eq_neg_one_mul (CommRing.add a b), CommRing.left_distrib]
  rw [← neg_eq_neg_one_mul a, ← neg_eq_neg_one_mul b]

theorem neg_neg_r (a : K) : CommRing.neg (CommRing.neg a) = a := by
  have h := congrArg (fun x => CommRing.add a x) (CommRing.add_neg_cancel (CommRing.neg a))
  rw [← CommRing.add_assoc, CommRing.add_neg_cancel, CommRing.zero_add, add_zero_r] at h
  exact h

theorem neg_mul_r (a b : K) : CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  rw [neg_eq_neg_one_mul a, CommRing.mul_assoc, ← neg_eq_neg_one_mul (CommRing.mul a b)]

theorem mul_neg_r (a b : K) : CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, neg_mul_r, CommRing.mul_comm]

def natCast (K : Type u) [CommRing K] : Nat → K
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (natCast K n) CommRing.one

def intCast (K : Type u) [CommRing K] : Int → K
  | Int.ofNat n => natCast K n
  | Int.negSucc n => CommRing.neg (natCast K (n + 1))

theorem natCast_zero : natCast K 0 = CommRing.zero := rfl
theorem natCast_succ (n : Nat) : natCast K (n + 1) = CommRing.add (natCast K n) CommRing.one := rfl

theorem natCast_add (m n : Nat) : natCast K (m + n) = CommRing.add (natCast K m) (natCast K n) := by
  induction n with
  | zero => simp [natCast, add_zero_r]
  | succ n ih =>
    have hsucc : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    rw [hsucc, natCast_succ, ih, natCast_succ, CommRing.add_assoc]

theorem natCast_mul (m n : Nat) : natCast K (m * n) = CommRing.mul (natCast K m) (natCast K n) := by
  induction n with
  | zero => simp [natCast, mul_zero_r]
  | succ n ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast_succ, CommRing.left_distrib, mul_one_r]

theorem intCast_zero : intCast K 0 = CommRing.zero := rfl
theorem intCast_one : intCast K 1 = CommRing.one := by
  change CommRing.add CommRing.zero CommRing.one = CommRing.one
  exact CommRing.zero_add CommRing.one

theorem intCast_neg (z : Int) : intCast K (-z) = CommRing.neg (intCast K z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      change (CommRing.zero : K) = CommRing.neg CommRing.zero
      have h : CommRing.add (CommRing.zero : K) (CommRing.neg CommRing.zero) = CommRing.zero :=
        CommRing.add_neg_cancel CommRing.zero
      rw [CommRing.zero_add] at h
      exact h.symm
    | succ k => rfl
  | negSucc n =>
    change natCast K (n + 1) = CommRing.neg (CommRing.neg (natCast K (n + 1)))
    exact (neg_neg_r (natCast K (n + 1))).symm

private theorem intCast_ofNat_sub (m n : Nat) :
    intCast K ((m : Int) - (n : Int)) = CommRing.add (natCast K m) (CommRing.neg (natCast K n)) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [heq]
    change natCast K (m - n) = CommRing.add (natCast K m) (CommRing.neg (natCast K n))
    have hcalc : CommRing.add (natCast K m) (CommRing.neg (natCast K n)) = natCast K (m - n) := by
      calc CommRing.add (natCast K m) (CommRing.neg (natCast K n))
          = CommRing.add (natCast K ((m - n) + n)) (CommRing.neg (natCast K n)) := by
              rw [← hm]
        _ = CommRing.add (CommRing.add (natCast K (m - n)) (natCast K n)) (CommRing.neg (natCast K n)) := by
              rw [natCast_add]
        _ = CommRing.add (natCast K (m - n)) (CommRing.add (natCast K n) (CommRing.neg (natCast K n))) := by
              rw [CommRing.add_assoc]
        _ = natCast K (m - n) := by
              rw [CommRing.add_neg_cancel, add_zero_r]
    exact hcalc.symm
  · have hn : m < n := Nat.lt_of_not_le h
    obtain ⟨k, hk⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
    have heq : (m : Int) - (n : Int) = Int.negSucc k := by omega
    rw [heq]
    change CommRing.neg (natCast K (k + 1)) = CommRing.add (natCast K m) (CommRing.neg (natCast K n))
    rw [hk]
    have hk2 : m + k + 1 = m + (k + 1) := by omega
    rw [hk2]
    have hcalc : CommRing.add (natCast K m) (CommRing.neg (natCast K (m + (k + 1)))) = CommRing.neg (natCast K (k + 1)) := by
      calc CommRing.add (natCast K m) (CommRing.neg (natCast K (m + (k + 1))))
          = CommRing.add (natCast K m) (CommRing.neg (CommRing.add (natCast K m) (natCast K (k + 1)))) := by
              rw [natCast_add]
        _ = CommRing.add (natCast K m) (CommRing.add (CommRing.neg (natCast K m)) (CommRing.neg (natCast K (k + 1)))) := by
              rw [neg_add_r]
        _ = CommRing.add (CommRing.add (natCast K m) (CommRing.neg (natCast K m))) (CommRing.neg (natCast K (k + 1))) := by
              rw [← CommRing.add_assoc]
        _ = CommRing.neg (natCast K (k + 1)) := by
              rw [CommRing.add_neg_cancel, CommRing.zero_add]
    exact hcalc.symm

theorem intCast_add (x y : Int) : intCast K (x + y) = CommRing.add (intCast K x) (intCast K y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change natCast K (a + b) = CommRing.add (natCast K a) (natCast K b)
      exact natCast_add a b
    | negSucc b =>
      have heq : (Int.ofNat a + Int.negSucc b) = (a : Int) - ((b + 1 : Nat) : Int) := rfl
      rw [heq, intCast_ofNat_sub]
      rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have heq : (Int.negSucc a + Int.ofNat b) = (b : Int) - ((a + 1 : Nat) : Int) := by
        rw [Int.add_comm]; rfl
      rw [heq, intCast_ofNat_sub, CommRing.add_comm]
      rfl
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [heq]
      change CommRing.neg (natCast K (a + b + 2)) =
        CommRing.add (CommRing.neg (natCast K (a + 1))) (CommRing.neg (natCast K (b + 1)))
      have hnat : a + b + 2 = (a + 1) + (b + 1) := by omega
      rw [hnat, natCast_add, neg_add_r]

theorem intCast_mul (x y : Int) : intCast K (x * y) = CommRing.mul (intCast K x) (intCast K y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change natCast K (a * b) = CommRing.mul (natCast K a) (natCast K b)
      exact natCast_mul a b
    | negSucc b =>
      have heq : Int.ofNat a * Int.negSucc b = -((a : Int) * ((b + 1 : Nat) : Int)) := by
        rw [Int.negSucc_eq, Int.mul_neg]
        rfl
      rw [heq, intCast_neg]
      change CommRing.neg (natCast K (a * (b + 1))) =
        CommRing.mul (natCast K a) (CommRing.neg (natCast K (b + 1)))
      rw [natCast_mul, mul_neg_r]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have heq : Int.negSucc a * Int.ofNat b = -(((a + 1 : Nat) : Int) * (b : Int)) := by
        rw [Int.negSucc_eq, Int.neg_mul]
        rfl
      rw [heq, intCast_neg]
      change CommRing.neg (natCast K ((a + 1) * b)) =
        CommRing.mul (CommRing.neg (natCast K (a + 1))) (natCast K b)
      rw [natCast_mul, neg_mul_r]
    | negSucc b =>
      have heq : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]
        rfl
      rw [heq]
      change natCast K ((a + 1) * (b + 1)) =
        CommRing.mul (CommRing.neg (natCast K (a + 1))) (CommRing.neg (natCast K (b + 1)))
      rw [natCast_mul, neg_mul_r, mul_neg_r, neg_neg_r]

def sumFin {n : Nat} (f : Fin n → K) : K :=
  match n with
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (sumFin (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem sumFin_zero (f : Fin 0 → K) : sumFin f = CommRing.zero := rfl

theorem sumFin_add {n : Nat} (f g : Fin n → K) :
    sumFin (fun i => CommRing.add (f i) (g i)) = CommRing.add (sumFin f) (sumFin g) := by
  induction n with
  | zero => simp [sumFin, add_zero_r]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [CommRing.add_assoc (sumFin (fun i => f i.castSucc)) (sumFin (fun i => g i.castSucc))
         (CommRing.add (f (Fin.last n)) (g (Fin.last n)))]
    rw [← CommRing.add_assoc (sumFin (fun i => g i.castSucc)) (f (Fin.last n)) (g (Fin.last n))]
    rw [CommRing.add_comm (sumFin (fun i => g i.castSucc)) (f (Fin.last n))]
    rw [CommRing.add_assoc (f (Fin.last n)) (sumFin (fun i => g i.castSucc)) (g (Fin.last n))]
    rw [← CommRing.add_assoc (sumFin (fun i => f i.castSucc)) (f (Fin.last n))
         (CommRing.add (sumFin (fun i => g i.castSucc)) (g (Fin.last n)))]

theorem sumFin_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    CommRing.mul c (sumFin f) = sumFin (fun i => CommRing.mul c (f i)) := by
  induction n with
  | zero => simp [sumFin, mul_zero_r]
  | succ n ih =>
    simp only [sumFin, CommRing.left_distrib]
    rw [ih (fun i => f i.castSucc)]

theorem sumFin_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    CommRing.mul (sumFin f) c = sumFin (fun i => CommRing.mul (f i) c) := by
  induction n with
  | zero => simp [sumFin, zero_mul_r]
  | succ n ih =>
    simp only [sumFin, right_distrib_r]
    rw [ih (fun i => f i.castSucc)]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → K) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    clear f
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sumFin, ← ih, add_zero_r]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_intCast {n : Nat} (f : Fin n → Int) :
    intCast K (Fin.foldl n (fun acc i => acc + f i) 0) = sumFin (fun i => intCast K (f i)) := by
  induction n with
  | zero => simp [Fin.foldl_zero, sumFin, intCast_zero]
  | succ n ih =>
    rw [Fin.foldl_succ_last, intCast_add, ih]
    rfl

theorem sumFin_zero_fn (n : Nat) : sumFin (fun _ : Fin n => (CommRing.zero : K)) = CommRing.zero := by
  induction n with
  | zero => rfl
  | succ n ihn => simp [sumFin, ihn, add_zero_r]

theorem sumFin_single_eq {n : Nat} (k : Fin n) (f : Fin n → K)
    (hzero : ∀ i : Fin n, i ≠ k → f i = CommRing.zero) :
    sumFin f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val = n
    · have hkeq : k = Fin.last n := Fin.ext hk
      subst hkeq
      have hpre : sumFin (fun i : Fin n => f i.castSucc) = CommRing.zero := by
        have h0 : (fun i : Fin n => f i.castSucc) = (fun _ : Fin n => CommRing.zero) := by
          funext i
          apply hzero i.castSucc
          intro heq
          have := congrArg Fin.val heq
          simp at this
          omega
        rw [h0]
        exact sumFin_zero_fn n
      rw [hpre, CommRing.zero_add]
    · have hklt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let j : Fin n := ⟨k.val, hklt⟩
      have hkeq : k = j.castSucc := Fin.ext rfl
      rw [hkeq]
      have hlast : f (Fin.last n) = CommRing.zero := by
        apply hzero (Fin.last n)
        intro heq
        have := congrArg Fin.val heq
        simp at this
        omega
      rw [hlast, add_zero_r]
      apply ih j (fun i => f i.castSucc)
      intro i hi
      apply hzero i.castSucc
      intro heq
      apply hi
      exact Fin.ext (by
        have := congrArg Fin.val heq
        simpa [j] using this)

end RingLemmas

def Mat3 (K : Type u) := Fin 3 → Fin 3 → K

def matMul {K : Type u} [CommRing K] (A B : Mat3 K) : Mat3 K :=
  fun p q => sumFin (fun k : Fin 3 => CommRing.mul (A p k) (B k q))

structure BilinearScheme (K : Type u) (r : Nat) where
  U : Fin r → Mat3 K
  V : Fin r → Mat3 K
  W : Fin r → Mat3 K

def evalScheme {K : Type u} [CommRing K] {r : Nat} (S : BilinearScheme K r) (A B : Mat3 K) : Mat3 K :=
  fun p q =>
    sumFin fun t : Fin r =>
      let alpha := sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => CommRing.mul (S.U t a b) (A a b)
      let beta := sumFin fun c : Fin 3 => sumFin fun d : Fin 3 => CommRing.mul (S.V t c d) (B c d)
      CommRing.mul (CommRing.mul alpha beta) (S.W t p q)

def IsMatrixMulScheme {K : Type u} [CommRing K] {r : Nat} (S : BilinearScheme K r) : Prop :=
  ∀ A B : Mat3 K, evalScheme S A B = matMul A B

def bilinearRankLe (K : Type u) [CommRing K] (r : Nat) : Prop :=
  ∃ S : BilinearScheme K r, IsMatrixMulScheme S

def liftMat3 (K : Type u) [CommRing K] (M : Mat3 Int) : Mat3 K :=
  fun i j => intCast K (M i j)

def liftScheme (K : Type u) [CommRing K] {r : Nat} (U V W : Fin r → Mat3 Int) : BilinearScheme K r where
  U := fun t => liftMat3 K (U t)
  V := fun t => liftMat3 K (V t)
  W := fun t => liftMat3 K (W t)

def brentSumInt {r : Nat} (U V W : Fin r → Mat3 Int) (a b c d p q : Fin 3) : Int :=
  Fin.foldl r (fun acc t => acc + U t a b * V t c d * W t p q) 0

def targetInt (a b c d p q : Fin 3) : Int :=
  if a == p && b == c && d == q then 1 else 0

def checkBrentInt {r : Nat} (U V W : Fin r → Mat3 Int) : Bool :=
  Fin.foldl 3 (fun ok1 a => ok1 &&
    Fin.foldl 3 (fun ok2 b => ok2 &&
      Fin.foldl 3 (fun ok3 c => ok3 &&
        Fin.foldl 3 (fun ok4 d => ok4 &&
          Fin.foldl 3 (fun ok5 p => ok5 &&
            Fin.foldl 3 (fun ok6 q => ok6 &&
              (brentSumInt U V W a b c d p q == targetInt a b c d p q)) true) true) true) true) true) true

private theorem foldl3_and_true {P : Fin 3 → Prop} [DecidablePred P]
    (h : Fin.foldl 3 (fun ok i => ok && decide (P i)) true = true) :
    ∀ i : Fin 3, P i := by
  have h012 : decide (P 0) = true ∧ decide (P 1) = true ∧ decide (P 2) = true := by
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, Bool.true_and, Bool.and_eq_true] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1, h2⟩
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact of_decide_eq_true h012.1
  | 1, _ => exact of_decide_eq_true h012.2.1
  | 2, _ => exact of_decide_eq_true h012.2.2

theorem checkBrentInt_sound {r : Nat} (U V W : Fin r → Mat3 Int)
    (h : checkBrentInt U V W = true) :
    ∀ a b c d p q : Fin 3, brentSumInt U V W a b c d p q = targetInt a b c d p q := by
  unfold checkBrentInt at h
  have ha := foldl3_and_true (P := fun a =>
    Fin.foldl 3 (fun ok2 b => ok2 &&
      Fin.foldl 3 (fun ok3 c => ok3 &&
        Fin.foldl 3 (fun ok4 d => ok4 &&
          Fin.foldl 3 (fun ok5 p => ok5 &&
            Fin.foldl 3 (fun ok6 q => ok6 &&
              (brentSumInt U V W a b c d p q == targetInt a b c d p q)) true) true) true) true) true = true) h
  intro a b c d p q
  have hb := foldl3_and_true (P := fun b =>
    Fin.foldl 3 (fun ok3 c => ok3 &&
      Fin.foldl 3 (fun ok4 d => ok4 &&
        Fin.foldl 3 (fun ok5 p => ok5 &&
          Fin.foldl 3 (fun ok6 q => ok6 &&
            (brentSumInt U V W a b c d p q == targetInt a b c d p q)) true) true) true) true = true) (ha a) b
  have hc := foldl3_and_true (P := fun c =>
    Fin.foldl 3 (fun ok4 d => ok4 &&
      Fin.foldl 3 (fun ok5 p => ok5 &&
        Fin.foldl 3 (fun ok6 q => ok6 &&
          (brentSumInt U V W a b c d p q == targetInt a b c d p q)) true) true) true = true) hb c
  have hd := foldl3_and_true (P := fun d =>
    Fin.foldl 3 (fun ok5 p => ok5 &&
      Fin.foldl 3 (fun ok6 q => ok6 &&
        (brentSumInt U V W a b c d p q == targetInt a b c d p q)) true) true = true) hc d
  have hp := foldl3_and_true (P := fun p =>
    Fin.foldl 3 (fun ok6 q => ok6 &&
      (brentSumInt U V W a b c d p q == targetInt a b c d p q)) true = true) hd p
  have hq := foldl3_and_true (P := fun q =>
    (brentSumInt U V W a b c d p q == targetInt a b c d p q) = true) hp q
  exact beq_iff_eq.mp hq

theorem brentInt_implies_matMul {K : Type u} [CommRing K] {r : Nat}
    (U V W : Fin r → Mat3 Int)
    (hb : ∀ a b c d p q : Fin 3, brentSumInt U V W a b c d p q = targetInt a b c d p q) :
    IsMatrixMulScheme (liftScheme K U V W) := by
  intro A B
  funext p q
  dsimp [evalScheme, liftScheme, liftMat3, matMul]
  have hterm : ∀ t : Fin r,
      CommRing.mul
        (CommRing.mul
          (sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => CommRing.mul (intCast K (U t a b)) (A a b))
          (sumFin fun c : Fin 3 => sumFin fun d : Fin 3 => CommRing.mul (intCast K (V t c d)) (B c d)))
        (intCast K (W t p q))
      =
      sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
        CommRing.mul (intCast K (U t a b * V t c d * W t p q)) (CommRing.mul (A a b) (B c d)) := by
    intro t
    rw [CommRing.mul_assoc]
    rw [sumFin_mul_right]
    apply congrArg sumFin; funext a
    rw [sumFin_mul_right]
    apply congrArg sumFin; funext b
    rw [sumFin_mul_right (fun c : Fin 3 => sumFin fun d : Fin 3 => CommRing.mul (intCast K (V t c d)) (B c d))]
    rw [sumFin_mul_left]
    apply congrArg sumFin; funext c
    rw [sumFin_mul_right (fun d : Fin 3 => CommRing.mul (intCast K (V t c d)) (B c d))]
    rw [sumFin_mul_left]
    apply congrArg sumFin; funext d
    rw [intCast_mul, intCast_mul]
    simp only [CommRing.mul_assoc]
    rw [CommRing.mul_comm (A a b), CommRing.mul_assoc (intCast K (V t c d))]
    rw [CommRing.mul_comm (B c d) (intCast K (W t p q))]
    rw [CommRing.mul_assoc (intCast K (W t p q)) (B c d) (A a b)]
    rw [CommRing.mul_comm (B c d) (A a b)]
  have hsum :
      sumFin (fun t : Fin r =>
        CommRing.mul
          (CommRing.mul
            (sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => CommRing.mul (intCast K (U t a b)) (A a b))
            (sumFin fun c : Fin 3 => sumFin fun d : Fin 3 => CommRing.mul (intCast K (V t c d)) (B c d)))
          (intCast K (W t p q)))
      =
      sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
        CommRing.mul (intCast K (brentSumInt U V W a b c d p q)) (CommRing.mul (A a b) (B c d)) := by
    have h1 : sumFin (fun t : Fin r =>
        CommRing.mul
          (CommRing.mul
            (sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => CommRing.mul (intCast K (U t a b)) (A a b))
            (sumFin fun c : Fin 3 => sumFin fun d : Fin 3 => CommRing.mul (intCast K (V t c d)) (B c d)))
          (intCast K (W t p q)))
        = sumFin (fun t : Fin r => sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
            CommRing.mul (intCast K (U t a b * V t c d * W t p q)) (CommRing.mul (A a b) (B c d))) := by
      apply congrArg sumFin; funext t; exact hterm t
    rw [h1, sumFin_comm]
    apply congrArg sumFin; funext a
    rw [sumFin_comm]
    apply congrArg sumFin; funext b
    rw [sumFin_comm]
    apply congrArg sumFin; funext c
    rw [sumFin_comm]
    apply congrArg sumFin; funext d
    rw [← sumFin_mul_right]
    unfold brentSumInt
    rw [sumFin_intCast]
  rw [hsum]
  have htar :
      (sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
        CommRing.mul (intCast K (brentSumInt U V W a b c d p q)) (CommRing.mul (A a b) (B c d)))
      =
      (sumFin fun a : Fin 3 => sumFin fun b : Fin 3 => sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
        CommRing.mul (intCast K (targetInt a b c d p q)) (CommRing.mul (A a b) (B c d))) := by
    apply congrArg sumFin; funext a
    apply congrArg sumFin; funext b
    apply congrArg sumFin; funext c
    apply congrArg sumFin; funext d
    rw [hb a b c d p q]
  rw [htar]
  rw [sumFin_single_eq p]
  · apply congrArg sumFin; funext b
    rw [sumFin_single_eq b]
    · rw [sumFin_single_eq q]
      · simp [targetInt, intCast_one, CommRing.one_mul]
      · intro d hd
        have hif : targetInt p b b d p q = 0 := by
          unfold targetInt
          have : (d == q) = false := beq_false_of_ne hd
          simp [this]
        rw [hif, intCast_zero, zero_mul_r]
    · intro c hc
      have h0d : ∀ d : Fin 3, targetInt p b c d p q = 0 := by
        intro d
        unfold targetInt
        have hbc : (b == c) = false := beq_false_of_ne (Ne.symm hc)
        simp [hbc]
      have hd : (fun d : Fin 3 => CommRing.mul (intCast K (targetInt p b c d p q)) (CommRing.mul (A p b) (B c d)))
          = (fun _ => CommRing.zero) := by
        funext d; rw [h0d d, intCast_zero, zero_mul_r]
      rw [hd]
      simp [sumFin, add_zero_r]
  · intro a ha
    have h0 : ∀ b c d : Fin 3, targetInt a b c d p q = 0 := by
      intro b c d
      unfold targetInt
      have hap : (a == p) = false := beq_false_of_ne ha
      simp [hap]
    have collapse3 : ∀ b : Fin 3,
        (sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
          CommRing.mul (intCast K (targetInt a b c d p q)) (CommRing.mul (A a b) (B c d))) = CommRing.zero := by
      intro b
      have hc : ∀ c : Fin 3, (sumFin fun d : Fin 3 =>
          CommRing.mul (intCast K (targetInt a b c d p q)) (CommRing.mul (A a b) (B c d))) = CommRing.zero := by
        intro c
        have hd : (fun d : Fin 3 => CommRing.mul (intCast K (targetInt a b c d p q)) (CommRing.mul (A a b) (B c d)))
            = (fun _ => CommRing.zero) := by
          funext d; rw [h0 b c d, intCast_zero, zero_mul_r]
        rw [hd]
        simp [sumFin, add_zero_r]
      have hcf : (fun c : Fin 3 => sumFin fun d : Fin 3 =>
          CommRing.mul (intCast K (targetInt a b c d p q)) (CommRing.mul (A a b) (B c d))) = (fun _ => CommRing.zero) := by
        funext c; exact hc c
      rw [hcf]
      simp [sumFin, add_zero_r]
    have hbf : (fun b : Fin 3 => sumFin fun c : Fin 3 => sumFin fun d : Fin 3 =>
        CommRing.mul (intCast K (targetInt a b c d p q)) (CommRing.mul (A a b) (B c d))) = (fun _ => CommRing.zero) := by
      funext b; exact collapse3 b
    rw [hbf]
    simp [sumFin, add_zero_r]

-- Transparent 3x3 matrix constructor (zero panic / zero Inhabited reliance)
private def m3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Mat3 Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22

private def zeroM3 : Mat3 Int := fun _ _ => 0

def ladermanU (t : Fin 23) : Mat3 Int :=
  match t.val with
  | 0  => m3  1  1  1 (-1) (-1)  0   0 (-1) (-1)
  | 1  => m3  1  0  0 (-1)   0   0   0   0    0
  | 2  => m3  0  0  0   0    1   0   0   0    0
  | 3  => m3 (-1) 0 0   1    1   0   0   0    0
  | 4  => m3  0  0  0   1    1   0   0   0    0
  | 5  => m3  1  0  0   0    0   0   0   0    0
  | 6  => m3 (-1) 0 0   0    0   0   1   1    0
  | 7  => m3 (-1) 0 0   0    0   0   1   0    0
  | 8  => m3  0  0  0   0    0   0   1   1    0
  | 9  => m3  1  1  1   0 (-1) (-1) (-1) (-1) 0
  | 10 => m3  0  0  0   0    0   0   0   1    0
  | 11 => m3  0  0 (-1) 0    0   0   0   1    1
  | 12 => m3  0  0  1   0    0   0   0   0 (-1)
  | 13 => m3  0  0  1   0    0   0   0   0    0
  | 14 => m3  0  0  0   0    0   0   0   1    1
  | 15 => m3  0  0 (-1) 0    1   1   0   0    0
  | 16 => m3  0  0  1   0    0 (-1)  0   0    0
  | 17 => m3  0  0  0   0    1   1   0   0    0
  | 18 => m3  0  1  0   0    0   0   0   0    0
  | 19 => m3  0  0  0   0    0   1   0   0    0
  | 20 => m3  0  0  0   1    0   0   0   0    0
  | 21 => m3  0  0  0   0    0   0   1   0    0
  | 22 => m3  0  0  0   0    0   0   0   0    1
  | _  => zeroM3

def ladermanV (t : Fin 23) : Mat3 Int :=
  match t.val with
  | 0  => m3  0  0  0   0    1   0   0   0    0
  | 1  => m3  0 (-1) 0  0    1   0   0   0    0
  | 2  => m3 (-1) 1 0   1 (-1) (-1) (-1) 0    1
  | 3  => m3  1 (-1) 0  0    1   0   0   0    0
  | 4  => m3 (-1) 1 0   0    0   0   0   0    0
  | 5  => m3  1  0  0   0    0   0   0   0    0
  | 6  => m3  1  0 (-1) 0    0   1   0   0    0
  | 7  => m3  0  0  1   0    0 (-1)  0   0    0
  | 8  => m3 (-1) 0 1   0    0   0   0   0    0
  | 9  => m3  0  0  0   0    0   1   0   0    0
  | 10 => m3 (-1) 0 1   1 (-1) (-1) (-1) 1    0
  | 11 => m3  0  0  0   0    1   0   1 (-1)   0
  | 12 => m3  0  0  0   0    1   0   0 (-1)   0
  | 13 => m3  0  0  0   0    0   0   1   0    0
  | 14 => m3  0  0  0   0    0   0 (-1)  1    0
  | 15 => m3  0  0  0   0    0   1   1   0 (-1)
  | 16 => m3  0  0  0   0    0   1   0   0 (-1)
  | 17 => m3  0  0  0   0    0   0 (-1)  0    1
  | 18 => m3  0  0  0   1    0   0   0   0    0
  | 19 => m3  0  0  0   0    0   0   0   1    0
  | 20 => m3  0  0  1   0    0   0   0   0    0
  | 21 => m3  0  1  0   0    0   0   0   0    0
  | 22 => m3  0  0  0   0    0   0   0   0    1
  | _  => zeroM3

def ladermanW (t : Fin 23) : Mat3 Int :=
  match t.val with
  | 0  => m3  0  1  0   0  0  0   0  0  0
  | 1  => m3  0  0  0   1  1  0   0  0  0
  | 2  => m3  0  0  0   1  0  0   0  0  0
  | 3  => m3  0  1  0   1  1  0   0  0  0
  | 4  => m3  0  1  0   0  1  0   0  0  0
  | 5  => m3  1  1  1   1  1  0   1  0  1
  | 6  => m3  0  0  1   0  0  0   1  0  1
  | 7  => m3  0  0  0   0  0  0   1  0  1
  | 8  => m3  0  0  1   0  0  0   0  0  1
  | 9  => m3  0  0  1   0  0  0   0  0  0
  | 10 => m3  0  0  0   0  0  0   1  0  0
  | 11 => m3  0  1  0   0  0  0   1  1  0
  | 12 => m3  0  0  0   0  0  0   1  1  0
  | 13 => m3  1  1  1   1  0  1   1  1  0
  | 14 => m3  0  1  0   0  0  0   0  1  0
  | 15 => m3  0  0  1   1  0  1   0  0  0
  | 16 => m3  0  0  0   1  0  1   0  0  0
  | 17 => m3  0  0  1   0  0  1   0  0  0
  | 18 => m3  1  0  0   0  0  0   0  0  0
  | 19 => m3  0  0  0   0  1  0   0  0  0
  | 20 => m3  0  0  0   0  0  1   0  0  0
  | 21 => m3  0  0  0   0  0  0   0  1  0
  | 22 => m3  0  0  0   0  0  0   0  0  1
  | _  => zeroM3

theorem laderman_check_brent : checkBrentInt ladermanU ladermanV ladermanW = true := by
  decide

theorem laderman_is_valid (K : Type u) [CommRing K] :
    IsMatrixMulScheme (liftScheme K ladermanU ladermanV ladermanW) :=
  brentInt_implies_matMul ladermanU ladermanV ladermanW (checkBrentInt_sound _ _ _ laderman_check_brent)

theorem bilinearRankLe_23 (K : Type u) [CommRing K] : bilinearRankLe K 23 :=
  ⟨liftScheme K ladermanU ladermanV ladermanW, laderman_is_valid K⟩

instance : CommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

theorem nonvacuity_witness_int : bilinearRankLe Int 23 := bilinearRankLe_23 Int

end Rank333
