import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AnyBracketing

/-!
Certificates for the drills of
`library/drills/dev.grp.foundations.generalised-associativity.any-bracketing.yaml`.

The identity `e` is `1`. In `S₃ = Equiv.Perm (Fin 3)` the points 1, 2, 3 are `0, 1, 2`, and the right
factor of a product acts first.
-/

/-! ### Do the brackets matter? -/

/-- A way to put brackets into a chain of numbers so that two things are joined at a time: a single
number, or two such ways joined by the last operation. -/
inductive Bracketing : Type
  | num (x : ℤ) : Bracketing
  | join (l r : Bracketing) : Bracketing

namespace Bracketing

/-- The numbers of the chain, from left to right. -/
def chain : Bracketing → List ℤ
  | num x => [x]
  | join l r => l.chain ++ r.chain

/-- The result, if the operation is subtraction. -/
def result : Bracketing → ℤ
  | num x => x
  | join l r => l.result - r.result

theorem chain_ne_nil (t : Bracketing) : t.chain ≠ [] := by
  induction t with
  | num x => simp [chain]
  | join l r hl _ => simp [chain, hl]

theorem chain_one {t : Bracketing} {a : ℤ} (h : t.chain = [a]) : t = num a := by
  cases t with
  | num x => simpa [chain] using h
  | join l r =>
    rcases List.append_eq_singleton_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h l.chain_ne_nil
    · exact absurd h r.chain_ne_nil

theorem chain_two {t : Bracketing} {a b : ℤ} (h : t.chain = [a, b]) :
    t = join (num a) (num b) := by
  cases t with
  | num x => simp [chain] at h
  | join l r =>
    rcases List.append_eq_cons_iff.1 h with ⟨h, -⟩ | ⟨l', hl, h⟩
    · exact absurd h l.chain_ne_nil
    rcases List.append_eq_cons_iff.1 h.symm with ⟨h', hr⟩ | ⟨l'', -, h⟩
    · subst h'; rw [chain_one hl, chain_one hr]
    · exact absurd (List.append_eq_nil_iff.1 h.symm).2 r.chain_ne_nil

theorem chain_three {t : Bracketing} {a b c : ℤ} (h : t.chain = [a, b, c]) :
    t = join (join (num a) (num b)) (num c) ∨ t = join (num a) (join (num b) (num c)) := by
  cases t with
  | num x => simp [chain] at h
  | join l r =>
    rcases List.append_eq_cons_iff.1 h with ⟨h, -⟩ | ⟨l', hl, h⟩
    · exact absurd h l.chain_ne_nil
    rcases List.append_eq_cons_iff.1 h.symm with ⟨h', hr⟩ | ⟨l'', hl', h⟩
    · subst h'; right; rw [chain_one hl, chain_two hr]
    rcases List.append_eq_cons_iff.1 h.symm with ⟨h', hr⟩ | ⟨l3, -, h⟩
    · subst h' hl'; left; rw [chain_two hl, chain_one hr]
    · exact absurd (List.append_eq_nil_iff.1 h.symm).2 r.chain_ne_nil

/-- There are exactly five ways to put brackets into a chain of four numbers. -/
theorem chain_four (t : Bracketing) (a b c d : ℤ) : t.chain = [a, b, c, d] ↔
    t = join (join (join (num a) (num b)) (num c)) (num d) ∨
    t = join (join (num a) (join (num b) (num c))) (num d) ∨
    t = join (join (num a) (num b)) (join (num c) (num d)) ∨
    t = join (num a) (join (join (num b) (num c)) (num d)) ∨
    t = join (num a) (join (num b) (join (num c) (num d))) := by
  constructor
  · intro h
    cases t with
    | num x => simp [chain] at h
    | join l r =>
      rcases List.append_eq_cons_iff.1 h with ⟨h, -⟩ | ⟨l', hl, h⟩
      · exact absurd h l.chain_ne_nil
      rcases List.append_eq_cons_iff.1 h.symm with ⟨h', hr⟩ | ⟨l'', hl', h⟩
      · subst h'; rw [chain_one hl]
        rcases chain_three hr with h | h <;> simp [h]
      rcases List.append_eq_cons_iff.1 h.symm with ⟨h', hr⟩ | ⟨l3, hl'', h⟩
      · subst h' hl'; rw [chain_two hl, chain_two hr]; simp
      rcases List.append_eq_cons_iff.1 h.symm with ⟨h', hr⟩ | ⟨l4, -, h⟩
      · subst h' hl'' hl'; rw [chain_one hr]
        rcases chain_three hl with h | h <;> simp [h]
      · exact absurd (List.append_eq_nil_iff.1 h.symm).2 r.chain_ne_nil
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> rfl

end Bracketing

open Bracketing

/-- Drill `…any-bracketing/brackets-in-a-difference`. The three differences of the question are `1`, `3`
and `7`, and the other two are both `5`. The ways to put brackets into the chain `8, 4, 2, 1` are the
five listed (and these are five different ways), and the results of subtracting in all these ways form
exactly the set `{1, 3, 5, 7}`, which has four elements. -/
theorem brackets_in_a_difference :
    (((8 - 4) - 2) - 1 : ℤ) = 1 ∧ ((8 - 4) - (2 - 1) : ℤ) = 3 ∧ (8 - ((4 - 2) - 1) : ℤ) = 7 ∧
    (8 - (4 - (2 - 1)) : ℤ) = 5 ∧ ((8 - (4 - 2)) - 1 : ℤ) = 5 ∧
    {t : Bracketing | t.chain = [8, 4, 2, 1]} =
      {join (join (join (num 8) (num 4)) (num 2)) (num 1),
        join (join (num 8) (join (num 4) (num 2))) (num 1),
        join (join (num 8) (num 4)) (join (num 2) (num 1)),
        join (num 8) (join (join (num 4) (num 2)) (num 1)),
        join (num 8) (join (num 4) (join (num 2) (num 1)))} ∧
    {t : Bracketing | t.chain = [8, 4, 2, 1]}.ncard = 5 ∧
    {x : ℤ | ∃ t : Bracketing, t.chain = [8, 4, 2, 1] ∧ t.result = x} = {1, 3, 5, 7} ∧
    {x : ℤ | ∃ t : Bracketing, t.chain = [8, 4, 2, 1] ∧ t.result = x}.ncard = 4 := by
  have ways : {t : Bracketing | t.chain = [8, 4, 2, 1]} =
      {join (join (join (num 8) (num 4)) (num 2)) (num 1),
        join (join (num 8) (join (num 4) (num 2))) (num 1),
        join (join (num 8) (num 4)) (join (num 2) (num 1)),
        join (num 8) (join (join (num 4) (num 2)) (num 1)),
        join (num 8) (join (num 4) (join (num 2) (num 1)))} := by
    ext t
    exact chain_four t 8 4 2 1
  have results : {x : ℤ | ∃ t : Bracketing, t.chain = [8, 4, 2, 1] ∧ t.result = x} =
      {1, 3, 5, 7} := by
    ext x
    simp only [chain_four, Set.mem_ofPred_eq, or_and_right, exists_or, exists_eq_left, result,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ways, ?_, results, ?_⟩
  · rw [ways]
    repeat rw [Set.ncard_insert_of_notMem (by simp)]
    rw [Set.ncard_singleton]
  · rw [results]
    repeat rw [Set.ncard_insert_of_notMem (by simp)]
    rw [Set.ncard_singleton]

/-- An operation on the integers satisfies `(x * y) * z = x * (y * z)` for all `x`, `y`, `z`. -/
def Assoc (op : ℤ → ℤ → ℤ) : Prop := ∀ x y z, op (op x y) z = op x (op y z)

/-- Drill `…any-bracketing/associative-or-not`. The larger of two numbers, `x + y + xy` and "always `x`"
are associative, with the values of both sides that the explanation gives; `xy + 1` and `|x - y|` are
not, by the numbers `0, 0, 1` and `1, 2, 3`, although they do not change when `x` and `y` are
exchanged. -/
theorem associative_or_not :
    Assoc (fun x y => max x y) ∧ ¬ Assoc (fun x y => x * y + 1) ∧
    Assoc (fun x y => x + y + x * y) ∧ ¬ Assoc (fun x y => |x - y|) ∧ Assoc (fun x _ => x) ∧
    (∀ x y z : ℤ, IsGreatest {x, y, z} (max (max x y) z)) ∧
    (∀ x y z : ℤ, (x + y + x * y) + z + (x + y + x * y) * z =
        x + y + z + x * y + y * z + x * z + x * y * z ∧
      x + (y + z + y * z) + x * (y + z + y * z) =
        x + y + z + x * y + y * z + x * z + x * y * z) ∧
    ((0 * 0 + 1) * 1 + 1 = (2 : ℤ) ∧ 0 * (0 * 1 + 1) + 1 = (1 : ℤ)) ∧
    (abs (abs (1 - 2) - 3) = (2 : ℤ) ∧ abs (1 - abs (2 - 3)) = (0 : ℤ)) ∧
    (∀ x y : ℤ, x * y + 1 = y * x + 1 ∧ |x - y| = |y - x|) := by
  refine ⟨fun x y z => max_assoc x y z, fun h => ?_, fun x y z => by ring, fun h => ?_,
    fun _ _ _ => rfl, fun x y z => ⟨?_, ?_⟩, fun x y z => ⟨by ring, by ring⟩, by norm_num,
    by decide, fun x y => ⟨by ring, abs_sub_comm x y⟩⟩
  · exact absurd (h 0 0 1) (by decide)
  · exact absurd (h 1 2 3) (by decide)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · rintro w (rfl | rfl | rfl) <;> omega

/-! ### Positive, zero, negative -/

/-- The three elements of the drill `…any-bracketing/one-exponent` as powers of `a`. -/
theorem one_exponent_laws (G : Type*) [Group G] (a : G) :
    (a⁻¹) ^ (-3 : ℤ) = a ^ (3 : ℤ) ∧ a ^ (2 : ℤ) * (a ^ (3 : ℤ)) ^ (-2 : ℤ) = a ^ (-4 : ℤ) ∧
    a ^ (-5 : ℤ) * a ^ (5 : ℤ) = a ^ (0 : ℤ) ∧ a ^ (0 : ℤ) = 1 :=
  ⟨by group, by group, by group, zpow_zero a⟩

/-- Drill `…any-bracketing/one-exponent`. In every group the three elements are `a³`, `a⁻⁴` and
`a⁰ = e`. For the element `a = 1` of the integers under addition (written as a product) no other
exponent is right, so these are the only exponents that serve for every group. -/
theorem one_exponent :
    (∀ (G : Type*) [Group G] (a : G),
      (a⁻¹) ^ (-3 : ℤ) = a ^ (3 : ℤ) ∧ a ^ (2 : ℤ) * (a ^ (3 : ℤ)) ^ (-2 : ℤ) = a ^ (-4 : ℤ) ∧
      a ^ (-5 : ℤ) * a ^ (5 : ℤ) = a ^ (0 : ℤ) ∧ a ^ (0 : ℤ) = 1) ∧
    (∃ a : Multiplicative ℤ, ∀ k : ℤ,
      ((a⁻¹) ^ (-3 : ℤ) = a ^ k → k = 3) ∧
      (a ^ (2 : ℤ) * (a ^ (3 : ℤ)) ^ (-2 : ℤ) = a ^ k → k = -4) ∧
      (a ^ (-5 : ℤ) * a ^ (5 : ℤ) = a ^ k → k = 0)) := by
  refine ⟨fun G _ a => one_exponent_laws G a, Multiplicative.ofAdd 1, fun k => ?_⟩
  have inj : ∀ m : ℤ, (Multiplicative.ofAdd (1 : ℤ)) ^ m = Multiplicative.ofAdd (1 : ℤ) ^ k →
      k = m := by
    intro m h
    have h' := congrArg Multiplicative.toAdd h
    simpa using h'.symm
  obtain ⟨h1, h2, h3, -⟩ :=
    one_exponent_laws (Multiplicative ℤ) (Multiplicative.ofAdd 1)
  exact ⟨fun h => inj 3 (h1 ▸ h), fun h => inj (-4) (h2 ▸ h), fun h => inj 0 (h3 ▸ h)⟩

/-- `S₃`, with `(1 2)`, `(1 3)` and `(1 2 3)`. -/
abbrev S3 := Equiv.Perm (Fin 3)
abbrev s12 : S3 := Equiv.swap 0 1
abbrev s13 : S3 := Equiv.swap 0 2
abbrev c123 : S3 := c[0, 1, 2]

/-- The power with exponent `-2` is a product of two inverses. -/
theorem zpow_neg_two' {G : Type*} [Group G] (x : G) : x ^ (-2 : ℤ) = x⁻¹ * x⁻¹ := by
  rw [zpow_neg, zpow_ofNat, pow_two, mul_inv_rev]

/-- Drill `…any-bracketing/negative-power-of-a-product`. In every group `(ab)⁻² = b⁻¹a⁻¹b⁻¹a⁻¹`, the
product of two factors `(ab)⁻¹ = b⁻¹a⁻¹`. In `S₃` with `a = (1 2)` and `b = (1 3)` none of the other
three is `(ab)⁻²`. The last of them is `(ba)⁻²` in every group. If `ab = ba`, all four are equal. -/
theorem negative_power_of_a_product :
    (∀ (G : Type*) [Group G] (a b : G),
      (a * b) ^ (-2 : ℤ) = b⁻¹ * a⁻¹ * b⁻¹ * a⁻¹ ∧
      (a * b) ^ (-2 : ℤ) = (a * b)⁻¹ * (a * b)⁻¹ ∧ (a * b)⁻¹ = b⁻¹ * a⁻¹ ∧
      a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ = (b * a) ^ (-2 : ℤ) ∧
      (a * b = b * a →
        a ^ (-2 : ℤ) * b ^ (-2 : ℤ) = (a * b) ^ (-2 : ℤ) ∧
        b ^ (-2 : ℤ) * a ^ (-2 : ℤ) = (a * b) ^ (-2 : ℤ) ∧
        a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ = (a * b) ^ (-2 : ℤ))) ∧
    ((s12 * s13) ^ (-2 : ℤ) ≠ s12 ^ (-2 : ℤ) * s13 ^ (-2 : ℤ) ∧
      (s12 * s13) ^ (-2 : ℤ) ≠ s13 ^ (-2 : ℤ) * s12 ^ (-2 : ℤ) ∧
      (s12 * s13) ^ (-2 : ℤ) ≠ s12⁻¹ * s13⁻¹ * s12⁻¹ * s13⁻¹) := by
  refine ⟨fun G _ a b => ⟨?_, zpow_neg_two' _, mul_inv_rev a b, ?_, fun h => ⟨?_, ?_, ?_⟩⟩,
    by decide, by decide, by decide⟩
  · simp only [zpow_neg_two', mul_inv_rev, mul_assoc]
  · simp only [zpow_neg_two', mul_inv_rev, mul_assoc]
  · exact ((show Commute a b from h).mul_zpow (-2)).symm
  · rw [h]; exact ((show Commute b a from h.symm).mul_zpow (-2)).symm
  · rw [h]; simp only [zpow_neg_two', mul_inv_rev, mul_assoc]

/-! ### Two letters -/

/-- Drill `…any-bracketing/from-minus-one-to-five`. If `(ab)⁻¹ = a⁻¹b⁻¹` in a group, then
`(ab)⁵ = a⁵b⁵`. The steps of the explanation: `(ab)⁻¹ = b⁻¹a⁻¹` always, the condition gives
`b⁻¹a⁻¹ = a⁻¹b⁻¹` and `ab = ba`, and for elements that commute the law holds for every integer. -/
theorem from_minus_one_to_five (G : Type*) [Group G] (a b : G) :
    ((a * b)⁻¹ = a⁻¹ * b⁻¹ → (a * b) ^ 5 = a ^ 5 * b ^ 5) ∧
    (a * b)⁻¹ = b⁻¹ * a⁻¹ ∧
    ((a * b)⁻¹ = a⁻¹ * b⁻¹ → b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹) ∧
    (b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ → a * b = b * a) ∧
    (a * b = b * a → ∀ n : ℤ, (a * b) ^ n = a ^ n * b ^ n) := by
  have back : b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ → a * b = b * a := by
    intro h
    simpa using congrArg (·⁻¹) h
  refine ⟨fun h => ?_, mul_inv_rev a b, fun h => (mul_inv_rev a b).symm.trans h, back,
    fun h n => (show Commute a b from h).mul_zpow n⟩
  exact (show Commute a b from back ((mul_inv_rev a b).symm.trans h)).mul_pow 5

/-- Drill `…any-bracketing/there-and-back-five-times`. In every group `(aba⁻¹)⁵`, which is the product
of the five factors written out, is `ab⁵a⁻¹`. In `S₃` with `a = (1 2 3)` and `b = (1 2)` none of the
other three is `(aba⁻¹)⁵`. -/
theorem there_and_back_five_times :
    (∀ (G : Type*) [Group G] (a b : G),
      (a * b * a⁻¹) ^ 5 = a * b ^ 5 * a⁻¹ ∧
      (a * b * a⁻¹) ^ 5 = (a * b * a⁻¹) * (a * b * a⁻¹) * (a * b * a⁻¹) * (a * b * a⁻¹) *
        (a * b * a⁻¹)) ∧
    ((c123 * s12 * c123⁻¹) ^ 5 ≠ c123 ^ 5 * s12 ^ 5 * c123 ^ (-5 : ℤ) ∧
      (c123 * s12 * c123⁻¹) ^ 5 ≠ s12 ^ 5 ∧
      (c123 * s12 * c123⁻¹) ^ 5 ≠ c123 * s12 ^ 5 * c123 ^ (-5 : ℤ)) := by
  refine ⟨fun G _ a b => ⟨conj_pow, by simp only [pow_succ, pow_zero, one_mul]⟩,
    by decide, by decide, by decide⟩

end Arche.Drills.Items.AnyBracketing
