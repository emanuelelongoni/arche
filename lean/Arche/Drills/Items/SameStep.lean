import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SameStep

/-!
Certificates for the drills of `library/drills/dev.set.numbers.laws.same-step.yaml`.
The natural numbers are Lean's `ℕ`, with `0` among them, and `s(n)` is `n + 1`. Only in
`which_is_given` is the sum not taken for granted.
-/

/-! ### Beginning and step -/

/-- Drill `dev.set.numbers.laws.same-step/same-order`. For every map `f` with `f(0) = 5` and
`f(n + 1) = f(n) + 2`, options 0 and 3 are `f(n)` for every `n`. Option 1 is not: it begins with `5` and
grows by `5`. Option 2 is not: it grows by `2` but begins with `7`, and it is `f(n)` for no `n`. There is
such a map, and options 0 and 3 begin with `5` and grow by `2`. -/
theorem same_order :
    (∀ f : ℕ → ℕ, f 0 = 5 → (∀ n, f (n + 1) = f n + 2) →
      (∀ n, f n = 5 + 2 * n) ∧ (¬ ∀ n, f n = 5 + 5 * n) ∧ (¬ ∀ n, f n = 7 + 2 * n) ∧
      (∀ n, f n = (n + 2) + (n + 3)) ∧ ∀ n, f n ≠ 7 + 2 * n) ∧
    (∃ f : ℕ → ℕ, f 0 = 5 ∧ ∀ n, f (n + 1) = f n + 2) ∧
    (5 + 2 * 0 = 5 ∧ ∀ n, 5 + 2 * (n + 1) = (5 + 2 * n) + 2) ∧
    (5 + 5 * 0 = 5 ∧ ∀ n, 5 + 5 * (n + 1) = (5 + 5 * n) + 5) ∧
    (7 + 2 * 0 = 7 ∧ ∀ n, 7 + 2 * (n + 1) = (7 + 2 * n) + 2) ∧
    ((0 + 2) + (0 + 3) = 5 ∧
      ∀ n, ((n + 1) + 2) + ((n + 1) + 3) = ((n + 2) + (n + 3)) + 2) := by
  refine ⟨fun f h0 hs => ?_, ⟨fun n => 5 + 2 * n, rfl, fun n => by ring⟩, ⟨rfl, fun n => by ring⟩,
    ⟨rfl, fun n => by ring⟩, ⟨rfl, fun n => by ring⟩, ⟨rfl, fun n => by ring⟩⟩
  have h : ∀ n, f n = 5 + 2 * n := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs, ih]; ring
  refine ⟨h, fun h1 => ?_, fun h2 => ?_, fun n => ?_, fun n => ?_⟩
  · have := h1 1; rw [h] at this; omega
  · have := h2 0; rw [h] at this; omega
  · rw [h]; omega
  · rw [h]; omega

/-- A set with a first element `zero`, a next element `succ n` for each `n`, and a sum of which nothing
is known but the two lines of the definition, `m + 0 = m` and `m + s(n) = s(m + n)`. Induction is not
assumed. -/
structure TwoLines (M : Type*) where
  /-- The first element `0`. -/
  zero : M
  /-- The next element `s(n)`. -/
  succ : M → M
  /-- The sum `m + n`. -/
  add : M → M → M
  /-- The first line of the definition. -/
  add_zero : ∀ m, add m zero = m
  /-- The second line of the definition. -/
  add_succ : ∀ m n, add m (succ n) = succ (add m n)

namespace TwoLines

variable {M : Type*} (T : TwoLines M)

/-- Option 0: `0 + n = n` for all `n`. -/
def ZeroAdd : Prop := ∀ n, T.add T.zero n = n

/-- Option 1: `m + 0 = m` for all `m`. -/
def AddZero : Prop := ∀ m, T.add m T.zero = m

/-- Option 2: `m + s(s(n)) = s(s(m + n))` for all `m` and `n`. -/
def AddSuccSucc : Prop := ∀ m n, T.add m (T.succ (T.succ n)) = T.succ (T.succ (T.add m n))

/-- Option 3: `s(m) + n = s(m + n)` for all `m` and `n`. -/
def SuccAdd : Prop := ∀ m n, T.add (T.succ m) n = T.succ (T.add m n)

/-- Proof by induction is allowed: a property of `0` that passes from each `n` to `s(n)` belongs to
all. -/
def Induction : Prop := ∀ p : M → Prop, p T.zero → (∀ n, p n → p (T.succ n)) → ∀ n, p n

/-- The natural numbers with their sum. -/
def nat : TwoLines ℕ := ⟨0, Nat.succ, (· + ·), fun _ => rfl, fun _ _ => rfl⟩

/-- The natural numbers and two further elements `x = inr true` and `y = inr false`, each its own next
element. A number is added as usual, by going on. Adding `x` gives `x` and adding `y` gives `y`, except
to `0`: here `0 + x = y` and `0 + y = x`. -/
def twoMore : TwoLines (ℕ ⊕ Bool) where
  zero := .inl 0
  succ := Sum.map Nat.succ id
  add
    | .inl m, .inl n => .inl (m + n)
    | .inr b, .inl _ => .inr b
    | .inl 0, .inr b => .inr (!b)
    | .inl (_ + 1), .inr b => .inr b
    | .inr _, .inr b => .inr b
  add_zero := by rintro (m | b) <;> rfl
  add_succ := by rintro ((_ | m) | b) (n | c) <;> rfl

/-- Options 1 and 2 follow from the two lines alone. -/
theorem given : T.AddZero ∧ T.AddSuccSucc :=
  ⟨T.add_zero, fun m n => by rw [T.add_succ, T.add_succ]⟩

/-- Options 0 and 3 follow from the two lines and induction. -/
theorem of_induction (h : T.Induction) : T.ZeroAdd ∧ T.SuccAdd := by
  refine ⟨h _ (T.add_zero _) fun n hn => ?_, fun m => h _ ?_ fun n hn => ?_⟩
  · rw [T.add_succ, hn]
  · rw [T.add_zero, T.add_zero]
  · rw [T.add_succ, hn, T.add_succ]

end TwoLines

open TwoLines in
/-- Drill `dev.set.numbers.laws.same-step/which-is-given`. Options 1 and 2 follow from the two lines
alone: they hold in every set with `0`, `s` and `+` that satisfies the two lines. Options 0 and 3 do not
follow: both fail in a set that satisfies the two lines, and in which moreover `0` is no next element
and different elements have different next ones. So induction cannot be avoided for them. With
induction they do follow, and all four are true for the natural numbers; the two lines determine their
sum. The two lines give the beginning `0 + 0 = 0` and the step `0 + s(n) = s(0 + n)`, but not the
conclusion for all `n`. -/
theorem which_is_given :
    ((∀ (M : Type*) (T : TwoLines M), T.AddZero ∧ T.AddSuccSucc) ∧
      ∃ (M : Type) (T : TwoLines M), (∀ n, T.succ n ≠ T.zero) ∧ Function.Injective T.succ ∧
        ¬ T.ZeroAdd ∧ ¬ T.SuccAdd) ∧
    (∀ (M : Type*) (T : TwoLines M), T.Induction → T.ZeroAdd ∧ T.SuccAdd) ∧
    (nat.Induction ∧ nat.ZeroAdd ∧ nat.AddZero ∧ nat.AddSuccSucc ∧ nat.SuccAdd) ∧
    (∀ T : TwoLines ℕ, T.zero = 0 → T.succ = Nat.succ → ∀ m n, T.add m n = m + n) ∧
    (∀ (M : Type*) (T : TwoLines M), T.add T.zero T.zero = T.zero ∧
      ∀ n, T.add T.zero (T.succ n) = T.succ (T.add T.zero n)) := by
  have hnat : nat.Induction := fun p h0 hs n => Nat.rec h0 hs n
  refine ⟨⟨fun _ T => T.given, ℕ ⊕ Bool, twoMore, ?_, ?_, fun h => ?_, fun h => ?_⟩, fun _ T => T.of_induction,
    ⟨hnat, fun n => Nat.zero_add n, fun _ => rfl, fun _ _ => rfl, fun m n => Nat.succ_add m n⟩,
    fun T h0 hs m n => ?_, fun M T => ⟨T.add_zero _, T.add_succ _⟩⟩
  · rintro (n | b) h
    · exact Nat.succ_ne_zero n (Sum.inl.inj h)
    · exact Sum.inr_ne_inl h
  · exact Sum.map_injective.2 ⟨Nat.succ_injective, Function.injective_id⟩
  · exact absurd (Sum.inr.inj (h (.inr true))) (by decide)
  · exact absurd (Sum.inr.inj (h (.inl 0) (.inr true))) (by decide)
  · induction n with
    | zero => rw [← h0, T.add_zero, h0, Nat.add_zero]
    | succ n ih =>
      have := T.add_succ m n
      rw [hs, ih] at this
      exact this

/-! ### One more bag -/

/-- Drill `dev.set.numbers.laws.same-step/one-more`. For all natural numbers with `m · n = 84` and
`m + n = 20` the three numbers are `105`, `124` and `400`. The equations of the explanation hold for all
`m` and `n`. There are such numbers, for instance `6` and `14`. -/
theorem one_more :
    (∀ m n : ℕ, m * n = 84 → m + n = 20 →
      (m + 1) * (n + 1) = 105 ∧ m * (n + 2) + 2 * n = 124 ∧ m * (m + n) + n * (m + n) = 400) ∧
    (∀ m n : ℕ, (m + 1) * (n + 1) = m * n + m + n + 1 ∧
      m * (n + 2) + 2 * n = m * n + 2 * (m + n) ∧
      m * (m + n) + n * (m + n) = (m + n) * (m + n)) ∧
    (∃ m n : ℕ, m * n = 84 ∧ m + n = 20) := by
  have e : ∀ m n : ℕ, (m + 1) * (n + 1) = m * n + m + n + 1 ∧
      m * (n + 2) + 2 * n = m * n + 2 * (m + n) ∧
      m * (m + n) + n * (m + n) = (m + n) * (m + n) :=
    fun m n => ⟨by ring, by ring, by ring⟩
  refine ⟨fun m n h1 h2 => ?_, e, 6, 14, rfl, rfl⟩
  obtain ⟨a, b, c⟩ := e m n
  refine ⟨?_, ?_, ?_⟩
  · rw [a]; omega
  · rw [b]; omega
  · rw [c, h2]

/-- Drill `dev.set.numbers.laws.same-step/needs-more`. Lines are counted from 0.
Line 1 is true for all `m` and `n`. The exchange of letters in line 2 is allowed: whoever refutes
`m < n` from `k · m = k · n`, for all `m` and `n`, has refuted `n < m` as well.
Line 3 does not follow: there are `k`, `m`, `n` with `k · m = k · n` and `m < n`, but not
`k · m < k · n`. This happens exactly for `k = 0`: from `m < n` follows `k · m ≤ k · n`, and the strict
inequality holds exactly if `k ≠ 0`.
The claim itself is false for `k = 0`, where all products are `0`, and true for each `k ≠ 0`. -/
theorem needs_more :
    (∀ m n : ℕ, m < n ∨ n < m ∨ m = n) ∧
    (∀ k : ℕ, (∀ m n : ℕ, k * m = k * n → ¬ m < n) → ∀ m n : ℕ, k * m = k * n → ¬ n < m) ∧
    (¬ ∀ k m n : ℕ, k * m = k * n → m < n → k * m < k * n) ∧
    (∀ k m n : ℕ, m < n → k * m ≤ k * n ∧ (k * m < k * n ↔ k ≠ 0)) ∧
    ((∀ m n : ℕ, 0 * m = 0 ∧ 0 * n = 0) ∧ ¬ ∀ m n : ℕ, 0 * m = 0 * n → m = n) ∧
    (∀ k : ℕ, k ≠ 0 → ∀ m n : ℕ, k * m = k * n → m = n) := by
  refine ⟨fun m n => by omega, fun k h m n e => h n m e.symm, fun h => ?_, fun k m n h => ⟨?_, ?_⟩,
    ⟨fun m n => ⟨Nat.zero_mul m, Nat.zero_mul n⟩, fun h => ?_⟩, fun k hk m n e => ?_⟩
  · exact absurd (h 0 0 1 rfl Nat.zero_lt_one) (by decide)
  · exact Nat.mul_le_mul_left k h.le
  · constructor
    · rintro h' rfl
      simp at h'
    · exact fun hk => Nat.mul_lt_mul_of_pos_left h (Nat.pos_of_ne_zero hk)
  · exact absurd (h 0 1 rfl) (by decide)
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) e

/-! ### What goes over -/

/-- Drill `dev.set.numbers.laws.same-step/laws-of-powers`. Options 0, 2 and 4 hold for all natural
numbers. Option 1 fails for `k = 2`, `m = n = 1`, with `2` and `4`, and option 3 for `k = m = 1`, `n = 2`,
with `4` and `2`. Here `m ^ 0 = 1` for every `m`, also for `0`. The last three parts compare the beginning
and the step in `n` for the two sides of options 0, 2 and 4: the steps multiply by `k`, by `k ^ m` and
by `k · m`. -/
theorem laws_of_powers :
    ((∀ k m n : ℕ, k ^ (m + n) = k ^ m * k ^ n) ∧
      (¬ ∀ k m n : ℕ, k ^ (m * n) = k ^ m * k ^ n) ∧
      (∀ k m n : ℕ, (k ^ m) ^ n = k ^ (m * n)) ∧
      (¬ ∀ k m n : ℕ, (k + m) ^ n = k ^ n + m ^ n) ∧
      (∀ k m n : ℕ, (k * m) ^ n = k ^ n * m ^ n)) ∧
    ((∀ m : ℕ, m ^ 0 = 1) ∧ ∀ m n : ℕ, m ^ (n + 1) = m ^ n * m) ∧
    ((2 ^ (1 * 1) = 2 ∧ 2 ^ 1 * 2 ^ 1 = 4) ∧ ((1 + 1) ^ 2 = 4 ∧ 1 ^ 2 + 1 ^ 2 = 2)) ∧
    (∀ k m : ℕ, (k ^ (m + 0) = k ^ m ∧ k ^ m * k ^ 0 = k ^ m) ∧
      ∀ n, k ^ (m + (n + 1)) = k ^ (m + n) * k ∧ k ^ m * k ^ (n + 1) = (k ^ m * k ^ n) * k) ∧
    (∀ k m : ℕ, ((k ^ m) ^ 0 = 1 ∧ k ^ (m * 0) = 1) ∧
      ∀ n, (k ^ m) ^ (n + 1) = (k ^ m) ^ n * k ^ m ∧ k ^ (m * (n + 1)) = k ^ (m * n) * k ^ m) ∧
    (∀ k m : ℕ, ((k * m) ^ 0 = 1 ∧ k ^ 0 * m ^ 0 = 1) ∧
      ∀ n, (k * m) ^ (n + 1) = (k * m) ^ n * (k * m) ∧
        k ^ (n + 1) * m ^ (n + 1) = (k ^ n * m ^ n) * (k * m)) := by
  refine ⟨⟨fun k m n => pow_add k m n, fun h => ?_, fun k m n => (pow_mul k m n).symm, fun h => ?_,
    fun k m n => mul_pow k m n⟩, ⟨fun m => pow_zero m, fun m n => pow_succ m n⟩, by decide,
    fun k m => ⟨⟨by simp, by simp⟩, fun n => ⟨by ring, by ring⟩⟩,
    fun k m => ⟨⟨by simp, by simp⟩, fun n => ⟨by ring, by ring⟩⟩,
    fun k m => ⟨⟨by simp, by simp⟩, fun n => ⟨by ring, by ring⟩⟩⟩
  · exact absurd (h 2 1 1) (by decide)
  · exact absurd (h 1 1 2) (by decide)

/-- Drill `dev.set.numbers.laws.same-step/tower-of-powers`. Whatever map `p`, with `p m n` for `mⁿ`,
satisfies `m⁰ = 1` and `m^{s(n)} = mⁿ · m` gives `(2³)² = 64`, `2^(3²) = 512`, `5⁰ = 1` and `0⁵ = 0`.
The usual power is such a map. The rest are the steps of the explanation. -/
theorem tower_of_powers :
    (∀ p : ℕ → ℕ → ℕ, (∀ m, p m 0 = 1) → (∀ m n, p m (n + 1) = p m n * m) →
      p (p 2 3) 2 = 64 ∧ p 2 (p 3 2) = 512 ∧ p 5 0 = 1 ∧ p 0 5 = 0) ∧
    ((∀ m : ℕ, m ^ 0 = 1) ∧ ∀ m n : ℕ, m ^ (n + 1) = m ^ n * m) ∧
    ((2 ^ 3) ^ 2 = 64 ∧ 2 ^ (3 ^ 2) = 512 ∧ 5 ^ 0 = 1 ∧ 0 ^ 5 = 0) ∧
    (2 ^ 3 = 8 ∧ 8 ^ 2 = 64 ∧ 3 * 2 = 6 ∧ 2 ^ 6 = 64 ∧ 3 ^ 2 = 9 ∧ 2 ^ 9 = 512 ∧
      0 ^ 5 = 0 ^ 4 * 0) := by
  refine ⟨fun p h0 hs => ?_, ⟨fun m => pow_zero m, fun m n => pow_succ m n⟩, by norm_num,
    by norm_num⟩
  have e : ∀ m n, p m n = m ^ n := by
    intro m n
    induction n with
    | zero => rw [h0, pow_zero]
    | succ n ih => rw [hs, ih, pow_succ]
  simp only [e]
  norm_num

/-- Drill `dev.set.numbers.laws.same-step/one-thing-repeated`. The bijective maps from `X` to itself are
`Equiv.Perm X`, and `a * b` is `a ∘ b`, first `b` and then `a`; `a ^ n` is `a` done `n` times.
Options 0 and 2 hold for every set `X`, finite or not, and all `a`: both sides are `a⁸`, and `a⁶`.
Options 1 and 3 fail for three things in a row, where `a` exchanges the first two and `b` the last two:
`a² ∘ b²` changes nothing and `(a ∘ b)²` does. For bijective maps option 3 holds exactly if
`a ∘ b = b ∘ a`. -/
theorem one_thing_repeated :
    ((∀ (X : Type*) (a : Equiv.Perm X), a ^ 3 * a ^ 5 = a ^ 5 * a ^ 3) ∧
      (¬ ∀ (X : Type) (a b : Equiv.Perm X), a * b = b * a) ∧
      (∀ (X : Type*) (a : Equiv.Perm X), (a ^ 2) ^ 3 = (a ^ 3) ^ 2) ∧
      ¬ ∀ (X : Type) (a b : Equiv.Perm X), (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧
    (∀ (X : Type*) (a b : Equiv.Perm X), ⇑(a * b) = a ∘ b ∧ ∀ n : ℕ, ⇑(a ^ n) = a^[n]) ∧
    (∀ (X : Type*) (a : Equiv.Perm X), a ^ 3 * a ^ 5 = a ^ 8 ∧ a ^ 5 * a ^ 3 = a ^ 8 ∧
      (a ^ 2) ^ 3 = a ^ 6 ∧ (a ^ 3) ^ 2 = a ^ 6) ∧
    (∀ (X : Type*) (a b : Equiv.Perm X), (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a) ∧
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     a * b ≠ b * a ∧ a ^ 2 * b ^ 2 = 1 ∧ (a * b) ^ 2 ≠ 1) := by
  have ex : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      (Equiv.swap 0 1 ^ 2 * Equiv.swap 1 2 ^ 2 : Equiv.Perm (Fin 3)) = 1 ∧
      ((Equiv.swap 0 1 * Equiv.swap 1 2) ^ 2 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  refine ⟨⟨fun X a => by group, fun h => ex.1 (h _ _ _), fun X a => by group,
    fun h => ex.2.2 ((h _ _ _).trans ex.2.1)⟩,
    fun X a b => ⟨rfl, fun n => (Equiv.Perm.iterate_eq_pow a n).symm⟩,
    fun X a => ⟨by group, by group, by group, by group⟩, fun X a b => ⟨fun h => ?_, fun h => ?_⟩, ex⟩
  · have h' : a * (b * a) * b = a * (a * b) * b := by
      simpa only [pow_two, mul_assoc] using h
    exact (mul_left_cancel (mul_right_cancel h')).symm
  · exact Commute.mul_pow h 2

end Arche.Drills.Items.SameStep
