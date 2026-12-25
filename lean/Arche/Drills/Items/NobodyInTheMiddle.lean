import Mathlib.Data.Set.Card
import Mathlib.Order.WellFounded
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for the fixed drills of `dev.set.numbers.least.nobody-in-the-middle`. A claim about natural
numbers is a map `P : ℕ → Prop`. A bag with `r` red and `b` blue sweets is the pair `(r, b)`. -/

namespace Arche.Drills.Items.NobodyInTheMiddle

/-! ### Is the help there? -/

/-- The step "if the claim is true for `n - d` for each `d` in `D`, it is true for `n`", for a claim about the
numbers from `1` on. It can be used at `n` only if all the numbers `n - d` are numbers from `1` on. -/
def Step (D : Finset ℕ) (P : ℕ → Prop) : Prop :=
  ∀ n, 1 ≤ n → (∀ d ∈ D, d + 1 ≤ n) → (∀ d ∈ D, P (n - d)) → P n

/-- The first cases in `F` are enough for the step `D`: whatever the claim is, if it is true for the numbers in
`F` and the step is right, it is true for all `n ≥ 1`. -/
def Enough (D F : Finset ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n ∈ F, P n) → Step D P → ∀ n, 1 ≤ n → P n

/-- If the step goes back by at most `k`, and by `k` in one place, and never by `0`, then the first cases in `F`
are enough exactly if `1, …, k` are among them. -/
theorem enough_iff {D : Finset ℕ} {k : ℕ} (hk : k ∈ D) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ k) (F : Finset ℕ) :
    Enough D F ↔ Finset.Icc 1 k ⊆ F := by
  constructor
  · intro h a ha
    by_contra haF
    rw [Finset.mem_Icc] at ha
    refine h (fun n => n ≠ a) (fun n hn e => haF (e ▸ hn)) ?_ a ha.1 rfl
    rintro n - hn - rfl
    have := hn k hk
    omega
  · intro h P hF hs n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hnk : n ≤ k
      · exact hF n (h (Finset.mem_Icc.2 ⟨hn, hnk⟩))
      · refine hs n hn (fun d hd => ?_) (fun d hd => ih _ ?_ ?_) <;> have := hD d hd <;> omega

/-- In the same situation `k` is the least number of first cases that are enough. -/
theorem least_number {D : Finset ℕ} {k : ℕ} (hk : k ∈ D) (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ k) :
    IsLeast {c | ∃ F : Finset ℕ, Enough D F ∧ F.card = c} k := by
  refine ⟨⟨Finset.Icc 1 k, (enough_iff hk hD _).2 subset_rfl, by simp⟩, ?_⟩
  rintro c ⟨F, hF, rfl⟩
  simpa using Finset.card_le_card ((enough_iff hk hD F).1 hF)

/-- Drill `dev.set.numbers.least.nobody-in-the-middle/how-many-first-cases`. The least number of first cases that
are enough, whatever the claim is, is `1` for the step from `n - 1`, `3` for the step from `n - 3`, and `2` for
the step from `n - 1` and `n - 2`. More exactly, first cases are enough exactly if `1`, or `1, 2, 3`, or `1, 2`
are among them. The last part says that the three steps can be used from `2`, from `4` and from `3` on. -/
theorem how_many_first_cases :
    (IsLeast {c | ∃ F : Finset ℕ, Enough {1} F ∧ F.card = c} 1 ∧
      IsLeast {c | ∃ F : Finset ℕ, Enough {3} F ∧ F.card = c} 3 ∧
      IsLeast {c | ∃ F : Finset ℕ, Enough {1, 2} F ∧ F.card = c} 2) ∧
    (∀ F : Finset ℕ, (Enough {1} F ↔ {1} ⊆ F) ∧ (Enough {3} F ↔ {1, 2, 3} ⊆ F) ∧
      (Enough {1, 2} F ↔ {1, 2} ⊆ F)) ∧
    (∀ P : ℕ → Prop, (Step {1} P ↔ ∀ n, 2 ≤ n → P (n - 1) → P n) ∧
      (Step {3} P ↔ ∀ n, 4 ≤ n → P (n - 3) → P n) ∧
      (Step {1, 2} P ↔ ∀ n, 3 ≤ n → P (n - 1) ∧ P (n - 2) → P n)) := by
  have a1 : (1 : ℕ) ∈ ({1} : Finset ℕ) ∧ ∀ d ∈ ({1} : Finset ℕ), 1 ≤ d ∧ d ≤ 1 := by decide
  have a3 : (3 : ℕ) ∈ ({3} : Finset ℕ) ∧ ∀ d ∈ ({3} : Finset ℕ), 1 ≤ d ∧ d ≤ 3 := by decide
  have a2 : (2 : ℕ) ∈ ({1, 2} : Finset ℕ) ∧ ∀ d ∈ ({1, 2} : Finset ℕ), 1 ≤ d ∧ d ≤ 2 := by decide
  refine ⟨⟨least_number a1.1 a1.2, least_number a3.1 a3.2, least_number a2.1 a2.2⟩,
    fun F => ⟨enough_iff a1.1 a1.2 F, enough_iff a3.1 a3.2 F, enough_iff a2.1 a2.2 F⟩,
    fun P => ⟨?_, ?_, ?_⟩⟩
  · simp only [Step, Finset.mem_singleton, forall_eq]
    exact ⟨fun h n hn => h n (by omega) (by omega), fun h n _ hn => h n (by omega)⟩
  · simp only [Step, Finset.mem_singleton, forall_eq]
    exact ⟨fun h n hn => h n (by omega) (by omega), fun h n _ hn => h n (by omega)⟩
  · simp only [Step, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨fun h n hn => h n (by omega) (by omega), fun h n _ hn => h n (by omega)⟩

/-- Drill `dev.set.numbers.least.nobody-in-the-middle/powers-are-one`. The powers are taken in the fractions, with
whole numbers as exponents.
Line 0 is true, and line 2 is true for every `n ≥ 0`, also for `n = 0`.
Line 3 does not follow for `n = 0`: what is supposed there is true, and the fraction is `2` and not `1`. Its
denominator is `2⁻¹ = 1/2`, and `-1` is no natural number.
For `n ≥ 1` line 3 does follow. As the supposition is false for the number `2` then, this is said for every
fraction `x` in place of `2`, and the reason is the one of the drill: `n` and `n - 1` are natural numbers up to
`n`.
Line 4 would follow from the step, for every `x`, and everything rests on the step from `0` to `1`: if
`x ^ 1 = 1`, then all powers are `1`. In truth `2 ^ n = 1` only for `n = 0`. -/
theorem powers_are_one :
    ((2 : ℚ) ^ (0 : ℤ) = 1 ∧
      (∀ n : ℕ, (2 : ℚ) ^ ((n : ℤ) + 1) = 2 ^ (n : ℤ) * 2 ^ (n : ℤ) / 2 ^ ((n : ℤ) - 1))) ∧
    ((∀ m : ℕ, m ≤ 0 → (2 : ℚ) ^ (m : ℤ) = 1) ∧
      (2 : ℚ) ^ (0 : ℤ) * 2 ^ (0 : ℤ) / 2 ^ ((0 : ℤ) - 1) = 2 ∧
      (2 : ℚ) ^ ((0 : ℤ) - 1) = 1 / 2 ∧ ¬ ∃ m : ℕ, (m : ℤ) = 0 - 1) ∧
    (∀ (x : ℚ) (n : ℕ), 1 ≤ n → (∀ m : ℕ, m ≤ n → x ^ (m : ℤ) = 1) →
      (∃ m : ℕ, m ≤ n ∧ (m : ℤ) = n - 1) ∧ x ^ (n : ℤ) = 1 ∧ x ^ ((n : ℤ) - 1) = 1 ∧
      x ^ (n : ℤ) * x ^ (n : ℤ) / x ^ ((n : ℤ) - 1) = 1) ∧
    (∀ x : ℚ, x ^ (0 : ℤ) = 1 →
      (∀ n : ℕ, (∀ m : ℕ, m ≤ n → x ^ (m : ℤ) = 1) → x ^ ((n : ℤ) + 1) = 1) →
      ∀ n : ℕ, x ^ (n : ℤ) = 1) ∧
    (∀ x : ℚ, x ^ (1 : ℤ) = 1 → ∀ n : ℕ, x ^ (n : ℤ) = 1) ∧
    (∀ n : ℕ, (2 : ℚ) ^ (n : ℤ) = 1 ↔ n = 0) := by
  refine ⟨⟨by norm_num, fun n => ?_⟩, ⟨?_, by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← zpow_add₀ two_ne_zero, ← zpow_sub₀ two_ne_zero]
    congr 1
    ring
  · intro m hm
    obtain rfl : m = 0 := by omega
    norm_num
  · rintro ⟨m, hm⟩
    omega
  · intro x n hn h
    have e : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h1 := h n le_rfl
    have h2 := h (n - 1) (by omega)
    rw [e] at h2
    exact ⟨⟨n - 1, by omega, e⟩, h1, h2, by rw [h1, h2]; norm_num⟩
  · intro x h0 hs n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · exact h0
      · have := hs n fun m hm => ih m (by omega)
        exact_mod_cast this
  · intro x hx n
    rw [zpow_one] at hx
    simp [hx]
  · intro n
    rw [zpow_natCast]
    refine ⟨fun h => ?_, fun h => by rw [h, pow_zero]⟩
    by_contra hn
    exact absurd h (one_lt_pow₀ (by norm_num) hn).ne'

/-- The amount `n` can be paid with stamps for `4` and for `7`. -/
def Payable (n : ℕ) : Prop := ∃ a b : ℕ, n = 4 * a + 7 * b

/-- An amount can be paid exactly if it is not one of nine numbers. -/
theorem payable_iff (n : ℕ) :
    ¬ Payable n ↔ n ∈ ({1, 2, 3, 5, 6, 9, 10, 13, 17} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    apply h
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h4 | h4 | h4 | h4
    · exact ⟨n / 4, 0, by omega⟩
    · exact ⟨(n - 21) / 4, 3, by omega⟩
    · exact ⟨(n - 14) / 4, 2, by omega⟩
    · exact ⟨(n - 7) / 4, 1, by omega⟩
  · rintro h ⟨a, b, e⟩
    omega

/-- Drill `dev.set.numbers.least.nobody-in-the-middle/four-and-seven`. The largest amount that cannot be paid is
`17`, and exactly `9` amounts `n ≥ 1` cannot be paid, namely `1, 2, 3, 5, 6, 9, 10, 13, 17`. The numbers `18` to
`21` can be paid, with `n` also `n + 4`, and so all numbers from `18` on. None of `17`, `17 - 7 = 10` and
`17 - 14 = 3` is divisible by `4`. -/
theorem four_and_seven :
    (IsGreatest {n | ¬ Payable n} 17 ∧ {n | 1 ≤ n ∧ ¬ Payable n}.ncard = 9) ∧
    {n | 1 ≤ n ∧ ¬ Payable n} = {1, 2, 3, 5, 6, 9, 10, 13, 17} ∧
    (Payable 18 ∧ Payable 19 ∧ Payable 20 ∧ Payable 21) ∧
    (∀ n, Payable n → Payable (n + 4)) ∧ (∀ n, 18 ≤ n → Payable n) ∧
    (¬ 4 ∣ 17 ∧ (17 - 7 = 10 ∧ ¬ 4 ∣ 10) ∧ (17 - 14 = 3 ∧ ¬ 4 ∣ 3)) := by
  have e : {n | 1 ≤ n ∧ ¬ Payable n} =
      (({1, 2, 3, 5, 6, 9, 10, 13, 17} : Finset ℕ) : Set ℕ) := by
    ext n
    change 1 ≤ n ∧ ¬ Payable n ↔ _
    rw [payable_iff, Finset.mem_coe]
    refine and_iff_right_of_imp fun h => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  refine ⟨⟨⟨(payable_iff 17).2 (by decide), fun n hn => ?_⟩, ?_⟩, ?_,
    ⟨⟨1, 2, rfl⟩, ⟨3, 1, rfl⟩, ⟨5, 0, rfl⟩, ⟨0, 3, rfl⟩⟩, ?_, fun n hn => ?_, by decide⟩
  · have := (payable_iff n).1 hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · rw [e, Set.ncard_coe_finset]
    decide
  · rw [e]
    simp
  · rintro n ⟨a, b, rfl⟩
    exact ⟨a + 1, b, by ring⟩
  · by_contra h
    have := (payable_iff n).1 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega

/-! ### The smallest and the way down -/

/-- Drill `dev.set.numbers.least.nobody-in-the-middle/has-a-least`. The first set has the least element `8`, and
the fourth, as a set of integers, has the least element `3`. The set of all fractions greater than `0` and the set
of all integers smaller than `5` have none: with each element its half, or the number before it, is a smaller
element. All numbers `12a - 9b` are divisible by `3`, and `12 - 9 = 3`; and every non-empty set of natural numbers
has a least element. -/
theorem has_a_least :
    ((∃ m, IsLeast {n : ℕ | n ^ 2 > 50} m) ∧ (¬ ∃ m, IsLeast {q : ℚ | 0 < q} m) ∧
      (¬ ∃ m, IsLeast {k : ℤ | k < 5} m) ∧
      ∃ m, IsLeast {k : ℤ | 0 < k ∧ ∃ a b : ℕ, k = 12 * a - 9 * b} m) ∧
    (IsLeast {n : ℕ | n ^ 2 > 50} 8 ∧ IsLeast {k : ℤ | 0 < k ∧ ∃ a b : ℕ, k = 12 * a - 9 * b} 3) ∧
    (∀ q : ℚ, 0 < q → 0 < q / 2 ∧ q / 2 < q) ∧ (∀ k : ℤ, k < 5 → k - 1 < 5 ∧ k - 1 < k) ∧
    ((∀ a b : ℕ, (3 : ℤ) ∣ 12 * a - 9 * b) ∧ (12 * (1 : ℕ) - 9 * (1 : ℕ) : ℤ) = 3) ∧
    (∀ A : Set ℕ, A.Nonempty → ∃ m, IsLeast A m) := by
  have h0 : IsLeast {n : ℕ | n ^ 2 > 50} 8 := by
    refine ⟨by norm_num, fun n (hn : n ^ 2 > 50) => ?_⟩
    by_contra h
    have : n ≤ 7 := by omega
    nlinarith
  have h3 : IsLeast {k : ℤ | 0 < k ∧ ∃ a b : ℕ, k = 12 * a - 9 * b} 3 := by
    refine ⟨⟨by norm_num, 1, 1, by norm_num⟩, ?_⟩
    rintro k ⟨hk, a, b, e⟩
    omega
  have h1 : ∀ q : ℚ, 0 < q → 0 < q / 2 ∧ q / 2 < q := fun q hq => ⟨half_pos hq, half_lt_self hq⟩
  have h2 : ∀ k : ℤ, k < 5 → k - 1 < 5 ∧ k - 1 < k := fun k hk => by omega
  refine ⟨⟨⟨8, h0⟩, ?_, ?_, ⟨3, h3⟩⟩, ⟨h0, h3⟩, h1, h2,
    ⟨fun a b => by omega, by norm_num⟩, fun A hA => ?_⟩
  · rintro ⟨m, hm, hl⟩
    exact absurd (hl (h1 m hm).1) (not_le.2 (h1 m hm).2)
  · rintro ⟨m, hm, hl⟩
    exact absurd (hl (h2 m hm).1) (not_le.2 (h2 m hm).2)
  · classical exact ⟨Nat.find hA, Nat.find_spec hA, fun n hn => Nat.find_min' hA hn⟩

/-- Drill `dev.set.numbers.least.nobody-in-the-middle/smallest-counterexample`. A sentence about `P` and `m` is
certain if it holds for every claim `P` and the smallest number `m` for which `P` is false. Options 0 and 2 are
certain, options 1 and 3 are not. Then: a claim that is false somewhere has such an `m`. The claim "`n` is not `5`"
refutes option 1, and a claim with `m = 0` refutes option 3, which holds exactly if `m` is not `0`. About larger
numbers nothing is known: for every `m` and every `Q` there is a claim that is first false for `m` and agrees with
`Q` for all larger numbers. -/
theorem smallest_counterexample :
    ((∀ (P : ℕ → Prop) (m : ℕ), IsLeast {n | ¬ P n} m → ∀ k, k < m → P k) ∧
      (¬ ∀ (P : ℕ → Prop) (m : ℕ), IsLeast {n | ¬ P n} m → ∀ k, m < k → ¬ P k) ∧
      (∀ (P : ℕ → Prop) (m : ℕ), IsLeast {n | ¬ P n} m → ¬ P m) ∧
      (¬ ∀ (P : ℕ → Prop) (m : ℕ), IsLeast {n | ¬ P n} m → ∃ k : ℕ, (k : ℤ) = m - 1 ∧ P k)) ∧
    (∀ P : ℕ → Prop, (∃ n, ¬ P n) → ∃ m, IsLeast {n | ¬ P n} m) ∧
    (IsLeast {n : ℕ | ¬ n ≠ 5} 5 ∧ ∀ k : ℕ, 5 < k → k ≠ 5) ∧
    (∃ P : ℕ → Prop, IsLeast {n | ¬ P n} 0) ∧
    (∀ (P : ℕ → Prop) (m : ℕ), IsLeast {n | ¬ P n} m →
      ((∃ k : ℕ, (k : ℤ) = m - 1 ∧ P k) ↔ m ≠ 0)) ∧
    (∀ (m : ℕ) (Q : ℕ → Prop), ∃ P : ℕ → Prop, IsLeast {n | ¬ P n} m ∧ ∀ k, m < k → (P k ↔ Q k)) := by
  have below : ∀ (P : ℕ → Prop) (m : ℕ), IsLeast {n | ¬ P n} m → ∀ k, k < m → P k := by
    intro P m h k hk
    by_contra hP
    exact absurd (h.2 hP) (not_le.2 hk)
  have five : IsLeast {n : ℕ | ¬ n ≠ 5} 5 :=
    ⟨by simp, fun n (hn : ¬ n ≠ 5) => (not_not.1 hn).ge⟩
  have zero : IsLeast {n : ℕ | ¬ (fun _ : ℕ => False) n} 0 := ⟨by simp, fun n _ => Nat.zero_le n⟩
  refine ⟨⟨below, fun h => h (fun n => n ≠ 5) 5 five 6 (by norm_num) (by norm_num), fun P m h => h.1,
    fun h => ?_⟩, fun P hP => ?_, ⟨five, fun k hk => by omega⟩, ⟨_, zero⟩, fun P m h => ⟨?_, fun hm => ?_⟩,
    fun m Q => ⟨fun k => k < m ∨ (m < k ∧ Q k), ⟨by simp, fun n hn => ?_⟩, fun k hk => ?_⟩⟩
  · obtain ⟨k, _, hk⟩ := h _ 0 zero
    exact hk
  · classical exact ⟨Nat.find hP, Nat.find_spec hP, fun n hn => Nat.find_min' hP hn⟩
  · rintro ⟨k, hk, _⟩ rfl
    omega
  · exact ⟨m - 1, by omega, below P m h _ (by omega)⟩
  · by_contra hlt
    exact hn (Or.inl (not_le.1 hlt))
  · constructor
    · rintro (h | h)
      · omega
      · exact h.2
    · exact fun h => Or.inr ⟨hk, h⟩

/-! ### Must it end? -/

/-- A game with bags, given by its moves, must end whatever the bag and the moves are: there is no endless sequence
of bags in which each arises from the one before by a move. -/
def MustEnd (move : ℕ × ℕ → ℕ × ℕ → Prop) : Prop :=
  ¬ ∃ bag : ℕ → ℕ × ℕ, ∀ n, move (bag n) (bag (n + 1))

/-- Take out a blue one. Or take out a red one and put in any number `k` of blue ones. -/
inductive Game₀ : ℕ × ℕ → ℕ × ℕ → Prop
  | blue (r b : ℕ) : Game₀ (r, b + 1) (r, b)
  | red (r b k : ℕ) : Game₀ (r + 1, b) (r, b + k)

/-- Take out a red one and put in a blue one. Or take out a blue one and put in a red one. -/
inductive Game₁ : ℕ × ℕ → ℕ × ℕ → Prop
  | red (r b : ℕ) : Game₁ (r + 1, b) (r, b + 1)
  | blue (r b : ℕ) : Game₁ (r, b + 1) (r + 1, b)

/-- Take out two of the same colour and put in one of the other colour. Or take out one. -/
inductive Game₂ : ℕ × ℕ → ℕ × ℕ → Prop
  | twoRed (r b : ℕ) : Game₂ (r + 2, b) (r, b + 1)
  | twoBlue (r b : ℕ) : Game₂ (r, b + 2) (r + 1, b)
  | oneRed (r b : ℕ) : Game₂ (r + 1, b) (r, b)
  | oneBlue (r b : ℕ) : Game₂ (r, b + 1) (r, b)

/-- Take out a red one and put in any number `k` of blue ones. Or take out two blue ones and put in a red one. -/
inductive Game₃ : ℕ × ℕ → ℕ × ℕ → Prop
  | red (r b k : ℕ) : Game₃ (r + 1, b) (r, b + k)
  | twoBlue (r b : ℕ) : Game₃ (r, b + 2) (r + 1, b)

/-- If each move leads to a smaller element of a well-founded order, the game must end. -/
theorem mustEnd_of_lt {α : Type*} [Preorder α] [WellFoundedLT α] {move : ℕ × ℕ → ℕ × ℕ → Prop}
    (size : ℕ × ℕ → α) (h : ∀ p q, move p q → size q < size p) : MustEnd move := by
  rintro ⟨bag, hbag⟩
  have key : ∀ (a : α) (n : ℕ), size (bag n) ≠ a := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      rintro n rfl
      exact ih _ (h _ _ (hbag n)) (n + 1) rfl
  exact key _ 0 rfl

/-- If two moves lead from a bag back to the same bag, the game need not end. -/
theorem not_mustEnd_of_back {move : ℕ × ℕ → ℕ × ℕ → Prop} {p q : ℕ × ℕ} (h : move p q)
    (h' : move q p) : ¬ MustEnd move := by
  refine not_not.2 ⟨fun n => if Even n then p else q, fun n => ?_⟩
  by_cases hn : Even n
  · simpa [hn, Nat.even_add_one] using h
  · simpa [hn, Nat.even_add_one] using h'

/-- Drill `dev.set.numbers.least.nobody-in-the-middle/which-games-end`. The first and the third game must end, the
second and the fourth need not. In the first each move makes the number of red ones smaller, or leaves it and
makes the number of blue ones smaller. In the third each move makes the number of all sweets smaller by `1`. In
the second and in the fourth the same bag can come back after two moves: a red one becomes a blue one and then a
red one again, and one red one becomes two blue ones and these become one red one. -/
theorem which_games_end :
    (MustEnd Game₀ ∧ ¬ MustEnd Game₁ ∧ MustEnd Game₂ ∧ ¬ MustEnd Game₃) ∧
    (∀ p q, Game₀ p q → q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) ∧
    (∀ p q, Game₂ p q → q.1 + q.2 + 1 = p.1 + p.2) ∧
    (∀ r b, Game₁ (r + 1, b) (r, b + 1) ∧ Game₁ (r, b + 1) (r + 1, b)) ∧
    (Game₃ (1, 0) (0, 2) ∧ Game₃ (0, 2) (1, 0)) := by
  have h0 : ∀ p q, Game₀ p q → q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2) := by
    rintro _ _ (⟨r, b⟩ | ⟨r, b, k⟩) <;> simp
  have h2 : ∀ p q, Game₂ p q → q.1 + q.2 + 1 = p.1 + p.2 := by
    rintro _ _ (⟨r, b⟩ | ⟨r, b⟩ | ⟨r, b⟩ | ⟨r, b⟩) <;> dsimp only <;> omega
  have h3 : Game₃ (1, 0) (0, 2) ∧ Game₃ (0, 2) (1, 0) := ⟨Game₃.red 0 0 2, Game₃.twoBlue 0 0⟩
  refine ⟨⟨mustEnd_of_lt (fun p => toLex p) fun p q h => Prod.Lex.toLex_lt_toLex.2 (h0 p q h),
    not_mustEnd_of_back (Game₁.red 0 0) (Game₁.blue 0 0),
    mustEnd_of_lt (fun p => p.1 + p.2) fun p q h => ?_, not_mustEnd_of_back h3.1 h3.2⟩, h0, h2,
    fun r b => ⟨Game₁.red r b, Game₁.blue r b⟩, h3⟩
  have := h2 p q h
  omega

end Arche.Drills.Items.NobodyInTheMiddle
