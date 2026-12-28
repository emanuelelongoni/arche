import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The laws of powers in monoids and semigroups, proved twice

`MonoidLaws`, `SemigroupLaws` and `AdditiveLaws` state the theorem
`grp.foundations.powers-in-a-monoid` once. It is then proved by induction on the exponent, and a
second time by counting factors and sorting.
-/

namespace Arche.Lessons.GroupProofs.Foundations.LawsOfMonoidPowers

universe u

/-- Powers in a set with a product and no neutral element: `a¹ = a` and `aⁿ⁺¹ = aⁿ a` for `n ≥ 1`.
The value at exponent `0` has no meaning and is never used. -/
def posPow {S : Type u} [Mul S] (a : S) : ℕ → S
  | 0 => a
  | 1 => a
  | n + 2 => posPow a (n + 1) * a

theorem posPow_one {S : Type u} [Mul S] (a : S) : posPow a 1 = a := rfl

theorem posPow_succ {S : Type u} [Mul S] (a : S) {n : ℕ} (hn : 1 ≤ n) :
    posPow a (n + 1) = posPow a n * a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- The recursion that defines powers in a monoid, the description of `aⁿ` as the left-normed
product of `n` factors `a`, and the three laws. -/
def MonoidLaws : Prop :=
  ∀ (M : Type u) [Monoid M] (a b : M) (m n : ℕ),
    (a ^ 0 = 1 ∧ a ^ (n + 1) = a ^ n * a ∧ a ^ 1 = a ∧
      (1 ≤ n → (List.replicate (n - 1) a).foldl (· * ·) a = a ^ n)) ∧
    (a ^ (m + n) = a ^ m * a ^ n ∧ a ^ m * a ^ n = a ^ n * a ^ m) ∧
    (a ^ m) ^ n = a ^ (m * n) ∧
    (a * b = b * a → (a * b) ^ n = a ^ n * b ^ n)

/-- The same laws in a semigroup, for exponents at least `1`. -/
def SemigroupLaws : Prop :=
  ∀ (S : Type u) [Semigroup S] (a b : S) (m n : ℕ), 1 ≤ m → 1 ≤ n →
    (posPow a (m + n) = posPow a m * posPow a n ∧
      posPow a m * posPow a n = posPow a n * posPow a m) ∧
    posPow (posPow a m) n = posPow a (m * n) ∧
    (a * b = b * a → posPow (a * b) n = posPow a n * posPow b n)

/-- The laws in additive notation. -/
def AdditiveLaws : Prop :=
  ∀ (A : Type u) [AddMonoid A] (a b : A) (m n : ℕ),
    (0 • a = 0 ∧ (n + 1) • a = n • a + a) ∧
    (m + n) • a = m • a + n • a ∧ n • (m • a) = (n * m) • a ∧
    (a + b = b + a → n • (a + b) = n • a + n • b)

/-- Additive notation is only another way of writing the same laws. -/
theorem additive_of_monoid (h : MonoidLaws.{u}) : AdditiveLaws.{u} := by
  intro A _ a b m n
  obtain ⟨⟨h0, hs, -, -⟩, ⟨h1, -⟩, h2, h3⟩ :=
    h (Multiplicative A) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) m n
  refine ⟨⟨h0, hs⟩, h1, ?_, h3⟩
  rw [Nat.mul_comm]
  exact h2

/-! ### Proof A: induction on the exponent -/

section Induction

variable {M : Type u} [Monoid M] {S : Type u} [Semigroup S]

theorem add_by_induction (a : M) (m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, mul_assoc, ← pow_succ]

theorem mul_by_induction (a : M) (m n : ℕ) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => rw [pow_zero, Nat.mul_zero, pow_zero]
  | succ n ih => rw [pow_succ, ih, ← add_by_induction, Nat.mul_succ]

theorem pass_by_induction {a b : M} (h : a * b = b * a) (n : ℕ) : b * a ^ n = a ^ n * b := by
  induction n with
  | zero => rw [pow_zero, mul_one, one_mul]
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← h, ← mul_assoc]

theorem product_by_induction {a b : M} (h : a * b = b * a) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    calc (a * b) ^ (n + 1) = (a * b) * (a * b) ^ n := by
          rw [Nat.add_comm, add_by_induction, pow_one]
      _ = a * (b * a ^ n) * b ^ n := by rw [ih]; simp only [mul_assoc]
      _ = a * (a ^ n * b) * b ^ n := by rw [pass_by_induction h]
      _ = (a * a ^ n) * (b * b ^ n) := by simp only [mul_assoc]
      _ = a ^ (n + 1) * b ^ (n + 1) := by
          rw [Nat.add_comm n 1, add_by_induction, add_by_induction, pow_one, pow_one]

theorem factors_by_induction (a : M) (n : ℕ) :
    (List.replicate n a).foldl (· * ·) a = a ^ (n + 1) := by
  induction n with
  | zero => rw [pow_succ, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih, pow_succ a (n + 1)]
    rfl

theorem pos_add_by_induction (a : S) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    posPow a (m + n) = posPow a m * posPow a n := by
  induction n, hn using Nat.le_induction with
  | base => exact posPow_succ a hm
  | succ n hn ih =>
    rw [← Nat.add_assoc, posPow_succ a (by omega), ih, mul_assoc, ← posPow_succ a hn]

theorem pos_mul_by_induction (a : S) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    posPow (posPow a m) n = posPow a (m * n) := by
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.mul_one]; rfl
  | succ n hn ih =>
    rw [posPow_succ _ hn, ih, ← pos_add_by_induction a (Nat.mul_pos hm hn) hm, Nat.mul_succ]

theorem pos_pass_by_induction {a b : S} (h : a * b = b * a) {n : ℕ} (hn : 1 ≤ n) :
    b * posPow a n = posPow a n * b := by
  induction n, hn using Nat.le_induction with
  | base => exact h.symm
  | succ n hn ih => rw [posPow_succ a hn, ← mul_assoc, ih, mul_assoc, ← h, ← mul_assoc]

theorem pos_product_by_induction {a b : S} (h : a * b = b * a) {n : ℕ} (hn : 1 ≤ n) :
    posPow (a * b) n = posPow a n * posPow b n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    calc posPow (a * b) (n + 1) = (a * b) * posPow (a * b) n := by
          rw [Nat.add_comm, pos_add_by_induction _ le_rfl hn, posPow_one]
      _ = a * (b * posPow a n) * posPow b n := by rw [ih]; simp only [mul_assoc]
      _ = a * (posPow a n * b) * posPow b n := by rw [pos_pass_by_induction h hn]
      _ = (a * posPow a n) * (b * posPow b n) := by simp only [mul_assoc]
      _ = posPow a (n + 1) * posPow b (n + 1) := by
          rw [Nat.add_comm n 1, pos_add_by_induction a le_rfl hn,
            pos_add_by_induction b le_rfl hn, posPow_one, posPow_one]

theorem monoidLaws_by_induction : MonoidLaws.{u} := by
  intro M _ a b m n
  refine ⟨⟨pow_zero a, pow_succ a n, ?_, ?_⟩, ⟨add_by_induction a m n, ?_⟩,
    mul_by_induction a m n, fun h => product_by_induction h n⟩
  · rw [pow_succ, pow_zero, one_mul]
  · intro hn
    rw [factors_by_induction, Nat.sub_add_cancel hn]
  · rw [← add_by_induction, Nat.add_comm, add_by_induction]

/-- `grp.foundations.powers-in-a-monoid.proof-induction-on-the-exponent`: each law by induction on
`n` with `m` fixed, law 2 from law 1, law 3 from the separate induction `b aⁿ = aⁿ b`; for a
semigroup every induction starts at `1`. -/
theorem laws_by_induction : MonoidLaws.{u} ∧ SemigroupLaws.{u} ∧ AdditiveLaws.{u} := by
  refine ⟨monoidLaws_by_induction, ?_, additive_of_monoid monoidLaws_by_induction⟩
  intro S _ a b m n hm hn
  refine ⟨⟨pos_add_by_induction a hm hn, ?_⟩, pos_mul_by_induction a hm hn,
    fun h => pos_product_by_induction h hn⟩
  rw [← pos_add_by_induction a hm hn, Nat.add_comm, pos_add_by_induction a hn hm]

end Induction

/-! ### Proof B: count the factors -/

section Counting

variable {S : Type u} [Semigroup S]

/-- `Bracketed xs x` says that `x` is a bracketed product of the nonempty sequence `xs`. -/
inductive Bracketed {S : Type u} [Mul S] : List S → S → Prop
  | leaf (a : S) : Bracketed [a] a
  | join {xs ys : List S} {x y : S} :
      Bracketed xs x → Bracketed ys y → Bracketed (xs ++ ys) (x * y)

theorem foldl_mul (x b : S) (ys : List S) :
    x * ys.foldl (· * ·) b = ys.foldl (· * ·) (x * b) := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, List.foldl_cons, ih, mul_assoc]

/-- Generalised associativity: every bracketed product is the left-normed one. -/
theorem Bracketed.leftNormed {xs : List S} {x : S} (h : Bracketed xs x) :
    ∃ a t, xs = a :: t ∧ x = t.foldl (· * ·) a := by
  induction h with
  | leaf a => exact ⟨a, [], rfl, rfl⟩
  | join _ _ hx hy =>
    obtain ⟨a, s, rfl, rfl⟩ := hx
    obtain ⟨b, t, rfl, rfl⟩ := hy
    refine ⟨a, s ++ b :: t, rfl, ?_⟩
    rw [List.foldl_append, List.foldl_cons, foldl_mul]

theorem Bracketed.unique {xs : List S} {x y : S} (hx : Bracketed xs x) (hy : Bracketed xs y) :
    x = y := by
  obtain ⟨a, s, h, rfl⟩ := hx.leftNormed
  obtain ⟨b, t, h', rfl⟩ := hy.leftNormed
  obtain ⟨rfl, rfl⟩ := List.cons.inj (h.symm.trans h')
  rfl

theorem exists_bracketed : ∀ xs : List S, xs ≠ [] → ∃ x, Bracketed xs x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, .leaf a⟩
  | a :: b :: t, _ => by
    obtain ⟨x, hx⟩ := exists_bracketed (b :: t) (List.cons_ne_nil _ _)
    exact ⟨a * x, Bracketed.join (.leaf a) hx⟩

/-- The power of a bracketed product is a bracketed product of the repeated sequence. -/
theorem bracketed_blocks {xs : List S} {x : S} (h : Bracketed xs x) {n : ℕ} (hn : 1 ≤ n) :
    Bracketed (List.replicate n xs).flatten (posPow x n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [posPow_one]
    simpa using h
  | succ n hn ih =>
    rw [posPow_succ x hn, List.replicate_succ', List.flatten_append]
    exact ih.join (by simpa using h)

/-- `aⁿ` is a bracketed product of `n` copies of `a`. -/
theorem bracketed_copies (a : S) {n : ℕ} (hn : 1 ≤ n) :
    Bracketed (List.replicate n a) (posPow a n) := by
  induction n, hn using Nat.le_induction with
  | base => exact .leaf a
  | succ n hn ih =>
    rw [posPow_succ a hn, List.replicate_succ']
    exact ih.join (.leaf a)

theorem pos_add_by_counting (a : S) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    posPow a (m + n) = posPow a m * posPow a n := by
  have h := (bracketed_copies a hm).join (bracketed_copies a hn)
  rw [← List.replicate_add] at h
  exact (bracketed_copies a (by omega)).unique h

theorem pos_mul_by_counting (a : S) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    posPow (posPow a m) n = posPow a (m * n) := by
  have h := bracketed_blocks (bracketed_copies a hm) hn
  rw [List.flatten_replicate_replicate, Nat.mul_comm] at h
  exact h.unique (bracketed_copies a (Nat.mul_pos hm hn))

/-- Two pieces with one common product may be exchanged inside a longer sequence. -/
theorem exchange (u v : List S) {xs ys : List S} {p x : S} (hx : Bracketed xs p)
    (hy : Bracketed ys p) (h : Bracketed (u ++ (xs ++ v)) x) : Bracketed (u ++ (ys ++ v)) x := by
  have right : ∃ q, Bracketed (xs ++ v) q ∧ Bracketed (ys ++ v) q := by
    by_cases hv : v = []
    · subst hv
      exact ⟨p, by simpa using hx, by simpa using hy⟩
    · obtain ⟨q, hq⟩ := exists_bracketed v hv
      exact ⟨p * q, hx.join hq, hy.join hq⟩
  obtain ⟨q, h₁, h₂⟩ := right
  by_cases hu : u = []
  · subst hu
    rw [List.nil_append] at h ⊢
    rwa [h.unique h₁]
  · obtain ⟨r, hr⟩ := exists_bracketed u hu
    rw [h.unique (hr.join h₁)]
    exact hr.join h₂

/-- The number of pairs of positions that are out of order in a word in two letters, where `false`
stands for `a` and `true` for `b`: a `b` at the earlier position and an `a` at the later one. -/
def outOfOrder : List Bool → ℕ
  | [] => 0
  | x :: w => outOfOrder w + if x then w.count false else 0

/-- Replacing an adjacent `b, a` by `a, b` lowers the number of out-of-order pairs by one. -/
theorem outOfOrder_replace (u v : List Bool) :
    outOfOrder (u ++ true :: false :: v) = outOfOrder (u ++ false :: true :: v) + 1 := by
  induction u with
  | nil => simp [outOfOrder]; omega
  | cons x u ih =>
    have hc : (u ++ true :: false :: v).count false = (u ++ false :: true :: v).count false := by
      simp
    simp only [List.cons_append, outOfOrder, ih, hc]
    omega

/-- Either some `b` is immediately followed by an `a`, or every `a` stands before every `b`. -/
theorem adjacent_or_sorted : ∀ w : List Bool,
    (∃ u v, w = u ++ true :: false :: v) ∨
      ∃ p q, w = List.replicate p false ++ List.replicate q true
  | [] => .inr ⟨0, 0, rfl⟩
  | x :: w => by
    rcases adjacent_or_sorted w with ⟨u, v, rfl⟩ | ⟨p, q, rfl⟩
    · exact .inl ⟨x :: u, v, rfl⟩
    · cases x with
      | false => exact .inr ⟨p + 1, q, rfl⟩
      | true =>
        cases p with
        | zero => exact .inr ⟨0, q + 1, rfl⟩
        | succ p => exact .inl ⟨[], List.replicate p false ++ List.replicate q true, rfl⟩

/-- Sorting, by induction on the number of out-of-order pairs. -/
theorem sorted_product {a b : S} (hab : a * b = b * a) (k : ℕ) :
    ∀ (w : List Bool) (x : S), outOfOrder w = k →
      Bracketed (w.map fun l => if l then b else a) x →
      Bracketed (List.replicate (w.count false) a ++ List.replicate (w.count true) b) x := by
  induction k with
  | zero =>
    intro w x hw h
    rcases adjacent_or_sorted w with ⟨u, v, rfl⟩ | ⟨p, q, rfl⟩
    · rw [outOfOrder_replace] at hw
      omega
    · simpa [List.count_replicate] using h
  | succ k ih =>
    intro w x hw h
    rcases adjacent_or_sorted w with ⟨u, v, rfl⟩ | ⟨p, q, rfl⟩
    · rw [outOfOrder_replace] at hw
      have hba : Bracketed [b, a] (a * b) := hab ▸ Bracketed.join (.leaf b) (.leaf a)
      have hab' : Bracketed [a, b] (a * b) := Bracketed.join (.leaf a) (.leaf b)
      have h' := ih (u ++ false :: true :: v) x (by omega) (by
        simpa using exchange (u.map fun l => if l then b else a)
          (v.map fun l => if l then b else a) hba hab' (by simpa using h))
      simpa using h'
    · simpa [List.count_replicate] using h

omit [Semigroup S] in
theorem alternating_word (a b : S) (n : ℕ) :
    ((List.replicate n [false, true]).flatten.map fun l => if l then b else a) =
        (List.replicate n [a, b]).flatten ∧
      (List.replicate n [false, true]).flatten.count false = n ∧
      (List.replicate n [false, true]).flatten.count true = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
        List.map_append, h₁]
      rfl
    · rw [List.replicate_succ, List.flatten_cons, List.count_append, h₂, Nat.add_comm]
      rfl
    · rw [List.replicate_succ, List.flatten_cons, List.count_append, h₃, Nat.add_comm]
      rfl

theorem pos_product_by_counting {a b : S} (hab : a * b = b * a) {n : ℕ} (hn : 1 ≤ n) :
    posPow (a * b) n = posPow a n * posPow b n := by
  have h := bracketed_blocks (Bracketed.join (.leaf a) (.leaf b)) hn
  obtain ⟨h₁, h₂, h₃⟩ := alternating_word a b n
  have hs := sorted_product hab _ (List.replicate n [false, true]).flatten _ rfl
    (by rw [h₁]; exact h)
  rw [h₂, h₃] at hs
  exact hs.unique ((bracketed_copies a hn).join (bracketed_copies b hn))

theorem posPow_eq_pow {M : Type u} [Monoid M] (a : M) {n : ℕ} (hn : 1 ≤ n) :
    posPow a n = a ^ n := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_succ, pow_zero, one_mul]; rfl
  | succ n hn ih => rw [posPow_succ a hn, ih, pow_succ]

theorem neutral_pow {M : Type u} [Monoid M] (n : ℕ) : (1 : M) ^ n = 1 := by
  induction n with
  | zero => exact pow_zero 1
  | succ n ih => rw [pow_succ, ih, mul_one]

theorem add_by_counting {M : Type u} [Monoid M] (a : M) (m n : ℕ) :
    a ^ (m + n) = a ^ m * a ^ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.zero_add, pow_zero, one_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.add_zero, pow_zero, mul_one]
  rw [← posPow_eq_pow a hm, ← posPow_eq_pow a hn, ← posPow_eq_pow a (by omega),
    pos_add_by_counting a hm hn]

theorem monoidLaws_by_counting : MonoidLaws.{u} := by
  intro M _ a b m n
  refine ⟨⟨pow_zero a, pow_succ a n, (posPow_eq_pow a le_rfl).symm, ?_⟩,
    ⟨add_by_counting a m n, ?_⟩, ?_, ?_⟩
  · intro hn
    obtain ⟨c, t, h, h'⟩ := (bracketed_copies a hn).leftNormed
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [List.replicate_succ] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rw [← posPow_eq_pow a hn, h', Nat.add_sub_cancel]
  · rw [← add_by_counting, Nat.add_comm, add_by_counting]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.mul_zero, pow_zero, pow_zero]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.zero_mul, pow_zero, neutral_pow]
    rw [← posPow_eq_pow a hm, ← posPow_eq_pow _ hn, ← posPow_eq_pow a (Nat.mul_pos hm hn),
      pos_mul_by_counting a hm hn]
  · intro hab
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, pow_zero, pow_zero, mul_one]
    rw [← posPow_eq_pow _ hn, ← posPow_eq_pow a hn, ← posPow_eq_pow b hn,
      pos_product_by_counting hab hn]

/-- `grp.foundations.powers-in-a-monoid.proof-count-the-factors`: a power is a bracketed product of
copies of `a`, bracketed products of one sequence agree, and for law 3 the sequence
`a, b, …, a, b` is sorted by induction on the number of out-of-order pairs. The nonempty case is
proved in a semigroup and gives the monoid laws for positive exponents; zero exponents are apart. -/
theorem laws_by_counting : MonoidLaws.{u} ∧ SemigroupLaws.{u} ∧ AdditiveLaws.{u} := by
  refine ⟨monoidLaws_by_counting, ?_, additive_of_monoid monoidLaws_by_counting⟩
  intro S _ a b m n hm hn
  refine ⟨⟨pos_add_by_counting a hm hn, ?_⟩, pos_mul_by_counting a hm hn,
    fun h => pos_product_by_counting h hn⟩
  rw [← pos_add_by_counting a hm hn, Nat.add_comm, pos_add_by_counting a hn hm]

end Counting

end Arche.Lessons.GroupProofs.Foundations.LawsOfMonoidPowers
