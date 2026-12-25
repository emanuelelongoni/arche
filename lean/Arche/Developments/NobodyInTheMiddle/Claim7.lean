import Arche.Lessons.First.W1Numbers.Least
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.NobodyInTheMiddle.Claim7

/-!
Certificate for the claim `m7` of `dev.set.numbers.least.nobody-in-the-middle`, stated in the problem
"Fractions made of ones".
-/

open Arche.Lessons.First.W1Numbers.Least (strong_induction least_element)

/-- `1/n` is the largest fraction with numerator 1 that is not larger than `x`. -/
def Largest (x : ℚ) (n : ℕ) : Prop :=
  0 < n ∧ (1 : ℚ) / n ≤ x ∧ ∀ m : ℕ, 0 < m → (1 : ℚ) / m ≤ x → (1 : ℚ) / m ≤ 1 / n

/-- `Procedure x l`: the procedure of the page, started with `x`, takes away `1/n` for the members
`n` of the list `l`, in this order, and then nothing is left. -/
inductive Procedure : ℚ → List ℕ → Prop
  | done : Procedure 0 []
  | take {x : ℚ} {n : ℕ} {l : List ℕ} : 0 < x → Largest x n → Procedure (x - 1 / n) l →
      Procedure x (n :: l)

/-- `1/m ≤ p/q` means `q ≤ m p`. -/
theorem unit_le_iff {p q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (1 : ℚ) / m ≤ p / q ↔ q ≤ m * p := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  rw [div_le_div_iff₀ hm' hq', one_mul, mul_comm (p : ℚ)]
  exact_mod_cast Iff.rfl

/-- `1/m ≤ 1/n` means `n ≤ m`. -/
theorem unit_le_unit {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (1 : ℚ) / m ≤ 1 / n ↔ n ≤ m := by
  simpa using unit_le_iff (p := 1) hn hm

/-- The largest fraction belongs to the least `n` with `n p ≥ q`. -/
theorem largest_iff {p q : ℕ} (hq : 0 < q) (n : ℕ) :
    Largest (p / q) n ↔ q ≤ n * p ∧ ∀ m, q ≤ m * p → n ≤ m := by
  have pos : ∀ {m}, q ≤ m * p → 0 < m := by
    intro m h
    rcases Nat.eq_zero_or_pos m with rfl | h'
    · omega
    · exact h'
  constructor
  · rintro ⟨hn, h, hmax⟩
    exact ⟨(unit_le_iff hq hn).1 h, fun m hm =>
      (unit_le_unit (pos hm) hn).1 (hmax m (pos hm) ((unit_le_iff hq (pos hm)).2 hm))⟩
  · rintro ⟨h, hmin⟩
    exact ⟨pos h, (unit_le_iff hq (pos h)).2 h, fun m hm h' =>
      (unit_le_unit hm (pos h)).2 (hmin m ((unit_le_iff hq hm).1 h'))⟩

/-- There is a least `n` with `n p ≥ q`. -/
theorem exists_least {p q : ℕ} (hp : 0 < p) : ∃ n, q ≤ n * p ∧ ∀ m, q ≤ m * p → n ≤ m :=
  least_element {n | q ≤ n * p} ⟨q, Nat.le_mul_of_pos_right q hp⟩

/-- One step: the inequalities for the numerator of what is left. -/
theorem step {p q n : ℕ} (hpq : p < q) (hn : q ≤ n * p) (hmin : ∀ m, q ≤ m * p → n ≤ m) :
    0 < n ∧ (n - 1) * p < q ∧ n * p - q < p ∧ n * p - q < q := by
  have h0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · omega
    · exact h
  have h1 : (n - 1) * p < q := by
    by_contra h
    have := hmin (n - 1) (by omega)
    omega
  have h2 : (n - 1) * p + p = n * p := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h0]
  exact ⟨h0, h1, by omega, by omega⟩

/-- What is left, with the denominator `n q`. -/
theorem rest {p q n : ℕ} (hq : 0 < q) (hn : 0 < n) (h : q ≤ n * p) :
    (p : ℚ) / q - 1 / n = ((n * p - q : ℕ) : ℚ) / ((n * q : ℕ) : ℚ) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub h]
  push_cast
  field_simp

/-- What is left is smaller than `1/n`. -/
theorem rest_lt {p q n : ℕ} (hq : 0 < q) (hn : 0 < n) (h : n * p - q < q) :
    ((n * p - q : ℕ) : ℚ) / ((n * q : ℕ) : ℚ) < 1 / n := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h' : ((n * p - q : ℕ) : ℚ) < q := by exact_mod_cast h
  push_cast
  rw [div_lt_div_iff₀ (mul_pos hn' hq') hn', one_mul, mul_comm]
  exact mul_lt_mul_of_pos_left h' hn'

/-- Every fraction that is taken is at most as large as what there was. -/
theorem taken_le {x : ℚ} {l : List ℕ} (h : Procedure x l) :
    0 ≤ x ∧ ∀ m ∈ l, 0 < m ∧ (1 : ℚ) / m ≤ x := by
  induction h with
  | done => exact ⟨le_rfl, fun m hm => absurd hm List.not_mem_nil⟩
  | @take x n l hx hn _ ih =>
    refine ⟨hx.le, fun m hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨hn.1, hn.2.1⟩
    · have h1 : (0 : ℚ) ≤ 1 / n := by positivity
      exact ⟨(ih.2 m hm).1, by linarith [(ih.2 m hm).2]⟩

/-- The fractions that are taken add up to the start. -/
theorem taken_sum {x : ℚ} {l : List ℕ} (h : Procedure x l) :
    (l.map fun n : ℕ => (1 : ℚ) / n).sum = x := by
  induction h with
  | done => rfl
  | take _ _ _ ih => rw [List.map_cons, List.sum_cons, ih]; ring

/-- The procedure leaves no choice. -/
theorem unique {x : ℚ} {l l' : List ℕ} (h : Procedure x l) (h' : Procedure x l') : l = l' := by
  induction h generalizing l' with
  | done =>
    cases h' with
    | done => rfl
    | take hx => exact absurd hx (lt_irrefl _)
  | @take x n l hx hn _ ih =>
    cases h' with
    | done => exact absurd hx (lt_irrefl _)
    | @take _ n' l' _ hn' h' =>
      obtain rfl : n = n' := le_antisymm
        ((unit_le_unit hn'.1 hn.1).1 (hn.2.2 n' hn'.1 hn'.2.1))
        ((unit_le_unit hn.1 hn'.1).1 (hn'.2.2 n hn.1 hn.2.1))
      rw [ih h']

/-- The procedure ends, by strong induction on the numerator; it has at most `p` steps, and the
denominators of the fractions taken grow. -/
theorem ends : ∀ p q : ℕ, p < q →
    ∃ l : List ℕ, Procedure (p / q) l ∧ l.length ≤ p ∧ l.Pairwise (· < ·) := by
  refine strong_induction _ fun p ih q hpq => ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact ⟨[], by simpa using Procedure.done, le_rfl, List.Pairwise.nil⟩
  have hq : 0 < q := hp.trans hpq
  obtain ⟨n, hn, hmin⟩ := exists_least (q := q) hp
  obtain ⟨h0, -, h2, h3⟩ := step hpq hn hmin
  obtain ⟨l, hl, hlen, hsort⟩ := ih (n * p - q) h2 (n * q)
    (h3.trans_le (Nat.le_mul_of_pos_left q h0))
  have hx : (0 : ℚ) < p / q := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  refine ⟨n :: l, Procedure.take hx ((largest_iff hq n).2 ⟨hn, hmin⟩) ?_, ?_,
    List.pairwise_cons.2 ⟨fun m hm => ?_, hsort⟩⟩
  · rw [rest hq h0 hn]
    exact hl
  · rw [List.length_cons]
    omega
  · obtain ⟨hm0, hm1⟩ := (taken_le hl).2 m hm
    have := hm1.trans_lt (rest_lt hq h0 h3)
    exact not_le.1 fun h => absurd ((unit_le_unit h0 hm0).2 h) (not_le.2 this)

/-- The procedure for `4/13`. -/
theorem four_thirteenths : Procedure (4 / 13) [4, 18, 468] := by
  have a : ∀ p q n : ℕ, 0 < p → 0 < q → (n - 1) * p < q → q ≤ n * p → Largest (p / q) n :=
    fun p q n _ hq h h' => (largest_iff hq n).2 ⟨h', fun m hm => by
      by_contra hlt
      have := Nat.mul_le_mul_right p (show m ≤ n - 1 by omega)
      omega⟩
  refine Procedure.take (by norm_num)
    (by simpa using a 4 13 4 (by decide) (by decide) (by decide) (by decide)) ?_
  rw [show (4 / 13 - 1 / (4 : ℕ) : ℚ) = 3 / 52 by norm_num]
  refine Procedure.take (by norm_num)
    (by simpa using a 3 52 18 (by decide) (by decide) (by decide) (by decide)) ?_
  rw [show (3 / 52 - 1 / (18 : ℕ) : ℚ) = 1 / 468 by norm_num]
  refine Procedure.take (by norm_num)
    (by simpa using a 1 468 468 (by decide) (by decide) (by decide) (by decide)) ?_
  rw [show (1 / 468 - 1 / (468 : ℕ) : ℚ) = 0 by norm_num]
  exact Procedure.done

/-- The claim `m7`. -/
theorem certificate :
    (∀ p q : ℕ, 0 < p → p < q →
      -- there is a least `n` with `n p ≥ q`, and `1/n` is the largest such fraction up to `p/q`
      (∃ n, q ≤ n * p ∧ ∀ m, q ≤ m * p → n ≤ m) ∧
      (∀ n, Largest (p / q) n ↔ q ≤ n * p ∧ ∀ m, q ≤ m * p → n ≤ m) ∧
      -- for this `n`; the subtraction `n p - q` is one of natural numbers, with `q ≤ n p`
      (∀ n, q ≤ n * p → (∀ m, q ≤ m * p → n ≤ m) →
        0 < n ∧ (n - 1) * p < q ∧
        (p : ℚ) / q - 1 / n = ((n * p - q : ℕ) : ℚ) / ((n * q : ℕ) : ℚ) ∧
        n * p - q < p ∧ n * p - q < q ∧ (p : ℚ) / q - 1 / n < 1 / n) ∧
      -- the procedure ends: exactly one list of denominators comes out, with at most `p` members,
      -- all different and even growing, and `p/q` is the sum of the fractions
      (∃! l : List ℕ, Procedure (p / q) l) ∧
      ∀ l : List ℕ, Procedure (p / q) l → l.length ≤ p ∧ l.Pairwise (· < ·) ∧ l.Nodup ∧
        (∀ n ∈ l, 0 < n) ∧ (l.map fun n : ℕ => (1 : ℚ) / n).sum = p / q) ∧
    -- the example
    Procedure (4 / 13) [4, 18, 468] ∧ (4 / 13 : ℚ) = 1 / 4 + 1 / 18 + 1 / 468 := by
  refine ⟨fun p q hp hpq => ?_, four_thirteenths, by norm_num⟩
  have hq : 0 < q := hp.trans hpq
  obtain ⟨l, hl, hlen, hsort⟩ := ends p q hpq
  refine ⟨exists_least hp, largest_iff hq, fun n hn hmin => ?_,
    ⟨l, hl, fun l' h' => unique h' hl⟩, fun l' h' => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := step hpq hn hmin
    exact ⟨h0, h1, rest hq h0 hn, h2, h3, rest hq h0 hn ▸ rest_lt hq h0 h3⟩
  · obtain rfl := unique h' hl
    exact ⟨hlen, hsort, hsort.imp fun h => h.ne, fun n hn => ((taken_le h').2 n hn).1,
      taken_sum h'⟩

end Arche.Developments.NobodyInTheMiddle.Claim7
