import Arche.Lessons.First.W1Numbers.Recursion

/-! Certificates for `set.numbers.laws.proof` and `set.numbers.false-powers.witness`.

The numbers are an arbitrary type `N` with the postulates. Its sum and product are any two operations
with the defining equations of `set.numbers.arithmetic`; by the recursion theorem there is exactly one
such pair. No arithmetic of Lean is used for the laws. -/

namespace Arche.Lessons.First.W1Numbers.Laws

open Recursion

universe u

/-- A type with the postulates and two operations that satisfy the four defining equations. -/
structure Arithmetic (N : Type u) [Zero N] [Add N] [Mul N] (s : N → N) : Prop
    extends Postulates (0 : N) s where
  add_zero : ∀ m : N, m + 0 = m
  add_succ : ∀ m n : N, m + s n = s (m + n)
  mul_zero : ∀ m : N, m * 0 = 0
  mul_succ : ∀ m n : N, m * s n = m * n + m

/-- `m ≤ n` if there is `k` with `m + k = n`. -/
def Le {N : Type u} [Add N] (m n : N) : Prop := ∃ k, m + k = n

/-- `m < n` if `m ≤ n` and `m ≠ n`. -/
def Lt {N : Type u} [Add N] (m n : N) : Prop := Le m n ∧ m ≠ n

@[inherit_doc] local infix:50 " ≼ " => Le
@[inherit_doc] local infix:50 " ≺ " => Lt

/-- An operation with given first values and a given rule in the second number: for each `m` the
recursion theorem gives exactly one map `n ↦ op m n`. -/
theorem operation {N : Type u} {zero : N} {s : N → N} (h : Postulates zero s) (c : N → N)
    (g : N → N → N) : ∃! op : N → N → N, (∀ m, op m zero = c m) ∧ ∀ m n, op m (s n) = g m (op m n) := by
  choose op hop uop using fun m => iteration h (c m) (g m)
  exact ⟨op, ⟨fun m => (hop m).1, fun m => (hop m).2⟩,
    fun op' h' => funext fun m => uop m (op' m) ⟨h'.1 m, h'.2 m⟩⟩

namespace Arithmetic
variable {N : Type u} [Zero N] [Add N] [Mul N] {s : N → N} (h : Arithmetic N s)
include h

theorem ind {P : N → Prop} (h0 : P 0) (hs : ∀ n, P n → P (s n)) (n : N) : P n :=
  h.subset_induction.prop h0 hs n

/-- Every number is `0` or a successor. -/
theorem zero_or_succ (n : N) : n = 0 ∨ ∃ j, n = s j :=
  h.ind (P := fun n => n = 0 ∨ ∃ j, n = s j) (.inl rfl) (fun n _ => .inr ⟨n, rfl⟩) n

/-- set.numbers.laws.proof, step 1. -/
theorem add_assoc (k m n : N) : (k + m) + n = k + (m + n) := by
  refine h.ind (P := fun n => (k + m) + n = k + (m + n)) ?_ (fun n ih => ?_) n
  · rw [h.add_zero, h.add_zero]
  · rw [h.add_succ, ih, h.add_succ, h.add_succ]

theorem zero_add (n : N) : 0 + n = n :=
  h.ind (P := fun n => 0 + n = n) (h.add_zero 0) (fun n ih => by rw [h.add_succ, ih]) n

theorem succ_add (m n : N) : s m + n = s (m + n) := by
  refine h.ind (P := fun n => s m + n = s (m + n)) ?_ (fun n ih => ?_) n
  · rw [h.add_zero, h.add_zero]
  · rw [h.add_succ, ih, h.add_succ]

/-- set.numbers.laws.proof, step 2. -/
theorem add_comm (m n : N) : m + n = n + m := by
  refine h.ind (P := fun n => m + n = n + m) ?_ (fun n ih => ?_) n
  · rw [h.add_zero, h.zero_add]
  · rw [h.add_succ, ih, h.succ_add]

/-- set.numbers.laws.proof, step 3, first claim. -/
theorem add_cancel (m n k : N) : m + k = n + k → m = n := by
  refine h.ind (P := fun k => m + k = n + k → m = n) (fun e => ?_) (fun k ih e => ih ?_) k
  · rwa [h.add_zero, h.add_zero] at e
  · rw [h.add_succ, h.add_succ] at e
    exact h.succ_cancel _ _ e

/-- set.numbers.laws.proof, step 3, second claim. -/
theorem add_eq_zero {m n : N} (e : m + n = 0) : m = 0 ∧ n = 0 := by
  rcases h.zero_or_succ n with rfl | ⟨j, rfl⟩
  · exact ⟨by rwa [h.add_zero] at e, rfl⟩
  · rw [h.add_succ] at e
    exact absurd e (h.succ_ne_zero _)

/-- set.numbers.laws.proof, step 4, first law. -/
theorem mul_add (k m n : N) : k * (m + n) = k * m + k * n := by
  refine h.ind (P := fun n => k * (m + n) = k * m + k * n) ?_ (fun n ih => ?_) n
  · rw [h.add_zero, h.mul_zero, h.add_zero]
  · rw [h.add_succ, h.mul_succ, ih, h.add_assoc, h.mul_succ]

/-- set.numbers.laws.proof, step 4, second law. -/
theorem mul_assoc (k m n : N) : (k * m) * n = k * (m * n) := by
  refine h.ind (P := fun n => (k * m) * n = k * (m * n)) ?_ (fun n ih => ?_) n
  · rw [h.mul_zero, h.mul_zero, h.mul_zero]
  · rw [h.mul_succ, ih, h.mul_succ, h.mul_add]

theorem zero_mul (n : N) : 0 * n = 0 :=
  h.ind (P := fun n => 0 * n = 0) (h.mul_zero 0)
    (fun n ih => by rw [h.mul_succ, ih, h.add_zero]) n

theorem succ_mul (m n : N) : s m * n = m * n + n := by
  refine h.ind (P := fun n => s m * n = m * n + n) ?_ (fun n ih => ?_) n
  · rw [h.mul_zero, h.mul_zero, h.add_zero]
  · calc s m * s n = (m * n + n) + s m := by rw [h.mul_succ, ih]
      _ = s ((m * n + n) + m) := h.add_succ _ _
      _ = s ((m * n + m) + n) := by rw [h.add_assoc, h.add_comm n m, h.add_assoc]
      _ = (m * n + m) + s n := (h.add_succ _ _).symm
      _ = m * s n + s n := by rw [h.mul_succ]

/-- set.numbers.laws.proof, step 5, first law. -/
theorem mul_comm (m n : N) : m * n = n * m := by
  refine h.ind (P := fun n => m * n = n * m) ?_ (fun n ih => ?_) n
  · rw [h.mul_zero, h.zero_mul]
  · rw [h.mul_succ, ih, h.succ_mul]

/-- set.numbers.laws.proof, step 5, second law, with `1 = s 0`. -/
theorem mul_one (m : N) : m * s 0 = m := by rw [h.mul_succ, h.mul_zero, h.zero_add]

theorem add_one (m : N) : m + s 0 = s m := by rw [h.add_succ, h.add_zero]

/-- `m + a = m` only for `a = 0`. -/
theorem eq_zero_of_add {m a : N} (e : m + a = m) : a = 0 :=
  h.add_cancel a 0 m (by rw [h.add_comm a m, e, h.zero_add])

/-! set.numbers.laws.proof, step 6. -/

theorem le_refl (m : N) : m ≼ m := ⟨0, h.add_zero m⟩

theorem le_trans {k m n : N} : k ≼ m → m ≼ n → k ≼ n := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a + b, (h.add_assoc k a b).symm⟩

theorem le_antisymm {m n : N} : m ≼ n → n ≼ m → m = n := by
  rintro ⟨a, rfl⟩ ⟨b, e⟩
  have h1 : a + b = 0 := h.eq_zero_of_add ((h.add_assoc m a b).symm.trans e)
  rw [(h.add_eq_zero h1).1, h.add_zero]

theorem le_total (m n : N) : m ≼ n ∨ n ≼ m := by
  refine h.ind (P := fun n => m ≼ n ∨ n ≼ m) (.inr ⟨m, h.zero_add m⟩) (fun n ih => ?_) n
  have next : n ≼ s n := ⟨s 0, h.add_one n⟩
  rcases ih with h1 | ⟨a, ha⟩
  · exact .inl (h.le_trans h1 next)
  · rcases h.zero_or_succ a with rfl | ⟨b, rfl⟩
    · rw [h.add_zero] at ha
      exact .inl (ha ▸ next)
    · exact .inr ⟨b, by rw [h.succ_add, ← h.add_succ, ha]⟩

/-! set.numbers.laws.proof, step 7. -/

/-- `m < n` means that `m + a = n` with `a ≠ 0`. -/
theorem lt_iff (m n : N) : m ≺ n ↔ ∃ a, a ≠ 0 ∧ m + a = n := by
  constructor
  · rintro ⟨⟨a, e⟩, hne⟩
    exact ⟨a, fun h0 => hne (by rw [← e, h0, h.add_zero]), e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨⟨a, e⟩, fun h1 => ha (h.eq_zero_of_add (e.trans h1.symm))⟩

theorem lt_iff_succ_le (m n : N) : m ≺ n ↔ m + s 0 ≼ n := by
  rw [h.lt_iff, h.add_one]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨b, rfl⟩ := (h.zero_or_succ a).resolve_left ha
    exact ⟨b, by rw [h.succ_add, ← h.add_succ, e]⟩
  · rintro ⟨b, e⟩
    exact ⟨s b, h.succ_ne_zero b, by rw [h.add_succ, ← h.succ_add, e]⟩

theorem add_lt {m n : N} (k : N) (hl : m ≺ n) : m + k ≺ n + k := by
  obtain ⟨a, ha, rfl⟩ := (h.lt_iff m n).1 hl
  exact (h.lt_iff _ _).2 ⟨a, ha, by rw [h.add_assoc, h.add_comm k a, h.add_assoc]⟩

/-- A product of numbers different from `0` is different from `0`. -/
theorem mul_ne_zero {a k : N} (ha : a ≠ 0) (hk : k ≠ 0) : a * k ≠ 0 := by
  obtain ⟨j, rfl⟩ := (h.zero_or_succ k).resolve_left hk
  rw [h.mul_succ]
  exact fun e => ha (h.add_eq_zero e).2

theorem mul_lt {m n k : N} (hk : k ≠ 0) (hl : m ≺ n) : m * k ≺ n * k := by
  obtain ⟨a, ha, rfl⟩ := (h.lt_iff m n).1 hl
  refine (h.lt_iff _ _).2 ⟨a * k, h.mul_ne_zero ha hk, ?_⟩
  rw [h.mul_comm m k, h.mul_comm a k, ← h.mul_add, h.mul_comm]

end Arithmetic

/-- The operations of `set.numbers.arithmetic`, used for `set.numbers.laws`. On every system with the postulates there is exactly one sum with
`m + 0 = m`, `m + s n = s (m + n)` and exactly one product with `m * 0 = 0`, `m * s n = m * n + m`. -/
theorem sum_and_product {N : Type u} {zero : N} {s : N → N} (h : Postulates zero s) :
    ∃! p : (N → N → N) × (N → N → N),
      ((∀ m, p.1 m zero = m) ∧ ∀ m n, p.1 m (s n) = s (p.1 m n)) ∧
      ((∀ m, p.2 m zero = zero) ∧ ∀ m n, p.2 m (s n) = p.1 (p.2 m n) m) := by
  obtain ⟨add, ha, ua⟩ := operation h id fun _ => s
  obtain ⟨mul, hm, um⟩ := operation h (fun _ => zero) fun m x => add x m
  refine ⟨(add, mul), ⟨ha, hm⟩, ?_⟩
  rintro ⟨add', mul'⟩ ⟨ha', hm'⟩
  obtain rfl : add' = add := ua add' ha'
  exact Prod.ext rfl (um mul' hm')

/-- **set.numbers.laws.proof.** The laws (a) to (d), with `1 = s 0`. The order is `m ≼ n` if
`m + k = n` for some `k`, and `m ≺ n` if `m ≼ n` and `m ≠ n`. By `sum_and_product` the operations exist
on every system with the postulates, and there is only one choice. -/
theorem laws {N : Type u} [Zero N] [Add N] [Mul N] (s : N → N) (hN : Postulates (0 : N) s)
    (add_zero : ∀ m : N, m + 0 = m) (add_succ : ∀ m n : N, m + s n = s (m + n))
    (mul_zero : ∀ m : N, m * 0 = 0) (mul_succ : ∀ m n : N, m * s n = m * n + m) :
    -- (a)
    ((∀ k m n : N, (k + m) + n = k + (m + n)) ∧ (∀ m n : N, m + n = n + m) ∧ (∀ m : N, m + 0 = m) ∧
      (∀ m n k : N, m + k = n + k → m = n) ∧ ∀ m n : N, m + n = 0 → m = 0 ∧ n = 0) ∧
    -- (b)
    ((∀ k m n : N, (k * m) * n = k * (m * n)) ∧ (∀ m n : N, m * n = n * m) ∧
      (∀ m : N, m * s 0 = m) ∧ (∀ k m n : N, k * (m + n) = k * m + k * n) ∧
      ∀ m n : N, m * n = 0 → m = 0 ∨ n = 0) ∧
    -- (c)
    ((∀ m : N, m ≼ m) ∧ (∀ m n : N, m ≼ n → n ≼ m → m = n) ∧
      (∀ k m n : N, k ≼ m → m ≼ n → k ≼ n) ∧ ∀ m n : N, m ≼ n ∨ n ≼ m) ∧
    -- (d)
    ((∀ m n k : N, m ≺ n → m + k ≺ n + k) ∧ (∀ m n k : N, m ≺ n → k ≠ 0 → m * k ≺ n * k) ∧
      ∀ m n : N, m ≺ n ↔ m + s 0 ≼ n) := by
  have h : Arithmetic N s := ⟨hN, add_zero, add_succ, mul_zero, mul_succ⟩
  refine ⟨⟨h.add_assoc, h.add_comm, h.add_zero, h.add_cancel, fun _ _ => h.add_eq_zero⟩,
    ⟨h.mul_assoc, h.mul_comm, h.mul_one, h.mul_add, fun m n e => ?_⟩,
    ⟨h.le_refl, fun _ _ => h.le_antisymm, fun _ _ _ => h.le_trans, h.le_total⟩,
    ⟨fun _ _ k => h.add_lt k, fun _ _ _ hl hk => h.mul_lt hk hl, h.lt_iff_succ_le⟩⟩
  by_contra hne
  exact h.mul_ne_zero (fun h0 => hne (.inl h0)) (fun h0 => hne (.inr h0)) e

/-! ### Powers -/

/-- The recursion for powers: `m ^ 0 = 1` and `m ^ (s n) = m ^ n * m`. -/
def IsPower (pow : ℕ → ℕ → ℕ) : Prop :=
  (∀ m, pow m 0 = 1) ∧ ∀ m n, pow m (Nat.succ n) = pow m n * m

/-- The refuted claim `set.numbers.false-powers`. -/
def PowersLikeProducts : Prop :=
  ∀ pow, IsPower pow → (∀ m n, pow m n = pow n m) ∧ ∀ k m n, pow (pow k m) n = pow k (pow m n)

/-- What the pattern does give. -/
theorem power_rules {pow : ℕ → ℕ → ℕ} (h : IsPower pow) (k m n : ℕ) :
    pow k (m + n) = pow k m * pow k n ∧ pow (pow k m) n = pow k (m * n) := by
  have sum : ∀ m n, pow k (m + n) = pow k m * pow k n := fun m =>
    nat_postulates.subset_induction.prop (by rw [Nat.add_zero, h.1, Nat.mul_one]) fun n ih => by
      rw [Nat.add_succ, h.2, ih, h.2, Nat.mul_assoc]
  refine ⟨sum m n, nat_postulates.subset_induction.prop
    (P := fun n => pow (pow k m) n = pow k (m * n)) ?_ (fun n ih => ?_) n⟩
  · rw [Nat.mul_zero, h.1, h.1]
  · rw [h.2, ih, Nat.mul_succ, sum]

/-- **set.numbers.false-powers.witness.** There is exactly one operation with the two equations, and
for it both laws of the claim fail: `2 ^ 3 = 8` and `3 ^ 2 = 9`, and `(2 ^ 1) ^ 2 = 4` while
`2 ^ (1 ^ 2) = 2`. The first case of the induction fails, since `n ^ 0 = 1` and `0 ^ n = 0` for
`n ≠ 0`. The two rules for a sum and a product in the exponent hold. -/
theorem powers_false :
    ¬ PowersLikeProducts ∧ (∃! pow, IsPower pow) ∧
    ∀ pow, IsPower pow →
      (pow 2 3 = 8 ∧ pow 3 2 = 9 ∧ ¬ ∀ m n, pow m n = pow n m) ∧
      (pow (pow 2 1) 2 = 4 ∧ pow 2 (pow 1 2) = 2 ∧
        ¬ ∀ k m n, pow (pow k m) n = pow k (pow m n)) ∧
      (∀ n, n ≠ 0 → pow n 0 = 1 ∧ pow 0 n = 0) ∧
      ∀ k m n, pow k (m + n) = pow k m * pow k n ∧ pow (pow k m) n = pow k (m * n) := by
  have ex : ∃! pow, IsPower pow := operation nat_postulates (fun _ => 1) fun m x => x * m
  have main : ∀ pow, IsPower pow →
      (pow 2 3 = 8 ∧ pow 3 2 = 9) ∧ pow (pow 2 1) 2 = 4 ∧ pow 2 (pow 1 2) = 2 := by
    rintro pow ⟨h0, hs⟩
    have one (m) : pow m 1 = m := by rw [hs m 0, h0, Nat.one_mul]
    have two (m) : pow m 2 = m * m := by rw [hs m 1, one]
    have three (m) : pow m 3 = m * m * m := by rw [hs m 2, two]
    exact ⟨⟨three 2, two 3⟩, by rw [one, two], by rw [two, Nat.mul_one, one]⟩
  refine ⟨fun h => ?_, ex, fun pow hp => ?_⟩
  · obtain ⟨pow, hp, -⟩ := ex
    have h1 := (h pow hp).1 2 3
    rw [(main pow hp).1.1, (main pow hp).1.2] at h1
    omega
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := main pow hp
    refine ⟨⟨h1, h2, fun h => ?_⟩, ⟨h3, h4, fun h => ?_⟩, fun n hn => ⟨hp.1 n, ?_⟩, power_rules hp⟩
    · have := h 2 3
      omega
    · have := h 2 1 2
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hp.2, Nat.mul_zero]

end Arche.Lessons.First.W1Numbers.Laws
