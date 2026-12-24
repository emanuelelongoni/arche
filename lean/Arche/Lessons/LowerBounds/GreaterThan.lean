import Arche.Lessons.LowerBounds.Equality

/-!
# Which number is larger
-/

namespace Arche.Lessons.LowerBounds.GreaterThan

open Protocol Fooling Equality

/-- The value is `1` if `x ≥ y`. -/
def atLeast (N : ℕ) (x y : Fin N) : Bool := decide (y ≤ x)

/-- The `n` binary digits of a number below `2 ^ n`. -/
def digits (n : ℕ) (x : Fin (2 ^ n)) : Fin n → Bool := fun i => x.val.testBit i

theorem digits_injective (n : ℕ) : Function.Injective (digits n) := by
  intro x y h
  refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have hb : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (x.2.trans_le hb), Nat.testBit_lt_two_pow (y.2.trans_le hb)]

/-- Step 1. The pairs `(x, x)` form a fooling set. -/
theorem count_atLeast {N : ℕ} {P : Prot (Fin N) (Fin N) Bool} (hP : P.Computes (atLeast N)) :
    N ≤ count P true := by
  classical
  let S : Finset (Fin N × Fin N) := Finset.univ.image fun x => (x, x)
  have hS : S.card = N := by
    rw [Finset.card_image_of_injective _ fun x x' h => congrArg Prod.fst h]
    simp
  refine hS.symm.le.trans (fooling_set hP true S ?_ ?_)
  · intro s hs
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    simp [atLeast]
  · intro s hs t ht hst
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 ht
    by_contra h
    push Not at h
    simp only [atLeast, decide_eq_true_eq] at h
    exact hst (by rw [le_antisymm h.2 h.1])

/-- Step 1. The least cost without coins. -/
theorem least_cost {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {c | ∃ P : Prot (Fin (2 ^ n)) (Fin (2 ^ n)) Bool,
      P.Computes (atLeast (2 ^ n)) ∧ P.cost = c} (n + 1) := by
  refine ⟨Prot.exists_send (digits n) (digits_injective n) _, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have h0 : atLeast (2 ^ n) ⟨0, by omega⟩ ⟨1, h1⟩ = false := by simp [atLeast]
  exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_two_pow hP (count_atLeast hP) h0)

/-- The number that belongs to the first half of a block of `2 N` digits. -/
def high (N : ℕ) (x : Fin (2 ^ (N + N))) : Fin (2 ^ N) :=
  ⟨x / 2 ^ N, Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact x.2)⟩

/-- The number that belongs to the second half of a block of `2 N` digits. -/
def low (N : ℕ) (x : Fin (2 ^ (N + N))) : Fin (2 ^ N) :=
  ⟨x % 2 ^ N, Nat.mod_lt _ (by positivity)⟩

/-- If the first halves are different, they decide. If they are equal, the second halves decide. -/
theorem atLeast_halves {N : ℕ} (x y : Fin (2 ^ (N + N))) :
    atLeast _ x y = if high N x = high N y then atLeast _ (low N x) (low N y)
      else atLeast _ (high N x) (high N y) := by
  have hx := Nat.div_add_mod x.val (2 ^ N)
  have hy := Nat.div_add_mod y.val (2 ^ N)
  have hx' := Nat.mod_lt x.val (Nat.two_pow_pos N)
  have hy' := Nat.mod_lt y.val (Nat.two_pow_pos N)
  simp only [atLeast, high, low, Fin.mk.injEq, Fin.le_def]
  split_ifs with h
  · rw [decide_eq_decide, ← hx, ← hy, h]
    simp [Nat.add_mod]
  · rw [decide_eq_decide]
    constructor
    · exact fun h' => Nat.div_le_div_right h'
    · intro h'
      have h2 : y.val / 2 ^ N + 1 ≤ x.val / 2 ^ N := by omega
      have h3 := Nat.mul_le_mul_left (2 ^ N) h2
      rw [mul_add, mul_one] at h3
      omega

/-- There is a protocol with public coins, a cost of at most `c` and an error of at most `ε` for
the comparison of numbers with `N` digits. -/
def Has (N c : ℕ) (ε : ℚ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
    (P : Ω → Prot (Fin (2 ^ N)) (Fin (2 ^ N)) Bool),
    (∀ ω, (P ω).cost ≤ c) ∧ ∀ x y, publicError P (atLeast (2 ^ N)) x y ≤ ε

/-- Step 2, the last round. The block has one digit, and both digits are sent. -/
theorem one_digit : Has 1 2 0 := by
  obtain ⟨P, hP, hc⟩ := Prot.exists_send (digits 1) (digits_injective 1) (atLeast (2 ^ 1))
  refine ⟨Unit, inferInstance, inferInstance, fun _ => P, fun _ => hc.le, fun x y => ?_⟩
  simp [publicError, hP x y]

/-- Step 2, one round. New coins are used for the test whether the first halves are equal. The
round adds the cost `k + 1` and the error `2 ^ (-k)`. -/
theorem round {N c : ℕ} {ε : ℚ} (k : ℕ) (h : Has N c ε) :
    Has (N + N) (k + 1 + c) (((2 : ℚ) ^ k)⁻¹ + ε) := by
  obtain ⟨Ω, _, _, P, hPc, hP⟩ := h
  obtain ⟨Λ, _, _, T, hTc, hT, -⟩ := public_coins N k
  let e : Fin (2 ^ (N + N)) → Fin N → Bool := digits N ∘ high N
  let R : Λ × Ω → Prot (Fin (2 ^ (N + N))) (Fin (2 ^ (N + N))) Bool := fun ω =>
    ((T ω.1).comap e e).bind fun b =>
      if b = true then (P ω.2).comap (low N) (low N) else (P ω.2).comap (high N) (high N)
  refine ⟨Λ × Ω, inferInstance, inferInstance, R, fun ω => ?_, fun x y => ?_⟩
  · have hb := Prot.cost_bind ((T ω.1).comap e e) (fun b : Bool =>
      if b = true then (P ω.2).comap (low N) (low N) else (P ω.2).comap (high N) (high N))
      (c := (P ω.2).cost) (by rintro (_ | _) <;> simp)
    have h1 := hPc ω.2
    simp only [R, hb, Prot.cost_comap, hTc]
    omega
  · classical
    -- the inputs of the rest of the protocol if the test is right
    let x' := if high N x = high N y then low N x else high N x
    let y' := if high N x = high N y then low N y else high N y
    let A := Finset.univ.filter fun a => (T a).run (e x) (e y) ≠ equality N (e x) (e y)
    let B := Finset.univ.filter fun ω => (P ω).run x' y' ≠ atLeast _ x' y'
    have hsub : (Finset.univ.filter fun ω => (R ω).run x y ≠ atLeast _ x y) ⊆
        A ×ˢ Finset.univ ∪ Finset.univ ×ˢ B := by
      intro ω hω
      have hω := (Finset.mem_filter.1 hω).2
      by_contra hn
      simp only [A, B, Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true, not_or, not_not] at hn
      obtain ⟨h1, h2⟩ := hn
      apply hω
      simp only [R, Prot.run_bind, Prot.run_comap, h1]
      rw [atLeast_halves]
      by_cases hh : high N x = high N y
      · have : equality N (e x) (e y) = true := by simp [equality, e, hh]
        simpa [this, hh, x', y'] using h2
      · have : equality N (e x) (e y) = false := by
          simp only [equality, decide_eq_false_iff_not]
          exact fun he => hh (digits_injective N he)
        simpa [this, hh, x', y'] using h2
    have hcard : (Finset.univ.filter fun ω => (R ω).run x y ≠ atLeast _ x y).card ≤
        A.card * Fintype.card Ω + Fintype.card Λ * B.card := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      simp
    have hcard' : ((Finset.univ.filter fun ω => (R ω).run x y ≠ atLeast _ x y).card : ℚ) ≤
        A.card * Fintype.card Ω + Fintype.card Λ * B.card := by exact_mod_cast hcard
    have hΩ : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hΛ : (0 : ℚ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
    calc publicError R (atLeast _) x y
        ≤ (A.card * Fintype.card Ω + Fintype.card Λ * B.card) / Fintype.card (Λ × Ω) :=
          div_le_div_of_nonneg_right hcard' (by positivity)
      _ = publicError T (equality N) (e x) (e y) + publicError P (atLeast _) x' y' := by
          simp only [publicError, Fintype.card_prod, Nat.cast_mul]
          change _ = (A.card : ℚ) / _ + (B.card : ℚ) / _
          field_simp
      _ ≤ _ := add_le_add (hT _ _) (hP _ _)

/-- Step 2. After `m` rounds. -/
theorem rounds (k m : ℕ) : Has (2 ^ m) (m * (k + 1) + 2) (m * ((2 : ℚ) ^ k)⁻¹) := by
  induction m with
  | zero => simpa using one_digit
  | succ m ih =>
    have h := round k ih
    rw [pow_succ, mul_two]
    convert h using 1
    · ring
    · push_cast; ring

/-- `x.logic.lower-bounds.greater-than.solution`. (a) For `n ≥ 1` the least cost of a protocol
without coins for `x ≥ y`, where `0 ≤ x, y < 2 ^ n`, is `n + 1`. (b) For `n = 2 ^ m` and every `k`
there is a protocol with public coins, a cost of at most `m (k + 1) + 2` and an error of at most
`m 2 ^ (-k)`. -/
theorem greater_than :
    (∀ n : ℕ, 1 ≤ n → IsLeast {c | ∃ P : Prot (Fin (2 ^ n)) (Fin (2 ^ n)) Bool,
      P.Computes (fun x y => decide (y ≤ x)) ∧ P.cost = c} (n + 1)) ∧
    ∀ m k : ℕ, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (P : Ω → Prot (Fin (2 ^ 2 ^ m)) (Fin (2 ^ 2 ^ m)) Bool),
      (∀ ω, (P ω).cost ≤ m * (k + 1) + 2) ∧
      ∀ x y, publicError P (fun x y => decide (y ≤ x)) x y ≤ m * ((2 : ℚ) ^ k)⁻¹ :=
  ⟨fun _ hn => least_cost hn, fun m k => rounds k m⟩

end Arche.Lessons.LowerBounds.GreaterThan
