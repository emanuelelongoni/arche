import Arche.Lessons.QuadraticForms.TwoAdic

set_option autoImplicit false

namespace Arche.Developments.NeverAlone.Claim1

open Arche.Lessons.QuadraticForms Arche.Lessons.Padic Shared OddPrimes TwoAdic

/-!
Certificate for the claim `m1` of `dev.nt.quadratic.product.never-alone`, stated in the opening,
in the section "Whoever repairs one place" and in its picture.

A place is a prime or infinity, and `v.Completion` is the field of the p-adic numbers or of the real
numbers.
-/

/-- The equation `z ^ 2 = a x ^ 2 + b y ^ 2` fails at the place `v`: over the field that belongs to
`v` it has only the solution zero. -/
def Fails (v : Place) (a b : ℤ) : Prop :=
  ∀ x y z : v.Completion, z ^ 2 = a * x ^ 2 + b * y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0

/-- The place that belongs to a prime number. -/
abbrev atPrime (p : ℕ) (hp : p.Prime := by norm_num) : Place := .prime ⟨p, hp⟩

/-- Different primes give different places. -/
@[simp] theorem prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Place.prime ⟨p, hp⟩ = atPrime q hq ↔ p = q :=
  ⟨fun h => congrArg Subtype.val (Place.prime.inj h), fun h => by subst h; rfl⟩

/-- An equation fails exactly if the symbol is not 1. -/
theorem fails_iff (v : Place) (a b : ℤ) :
    Fails v a b ↔ ¬ hilb (a : v.Completion) (b : v.Completion) = 1 := by
  rw [hilb_one]
  constructor
  · rintro h ⟨x, y, z, ne, e⟩
    obtain ⟨rfl, rfl, rfl⟩ := h x y z e
    exact ne rfl
  · intro h x y z e
    by_contra n
    exact h ⟨x, y, z, by simpa using n, e⟩

/-- At infinity an equation fails exactly if both numbers are negative. -/
theorem infinite_iff (a b : ℤ) : Fails .infinite a b ↔ a < 0 ∧ b < 0 := by
  rw [fails_iff]
  exact Int.units_ne_iff_eq_neg.trans ((real (a : ℝ) (b : ℝ)).trans (by norm_cast))

/-- An integer that `p` does not divide is a unit of the p-adic integers. -/
theorem unit {p : ℕ} [Fact p.Prime] {a : ℤ} (h : ¬ (p : ℤ) ∣ a) : IsUnit (a : ℤ_[p]) := by
  rw [Squares.unitRed, map_intCast]
  exact fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e)

/-- At an odd prime that divides neither number the equation does not fail. -/
theorem other {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : ¬ Fails (atPrime p hp) a b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [fails_iff, not_not]
  have h := units h2 (unit ha) (unit hb)
  push_cast at h
  exact h

/-- At an odd prime `p` that divides `b = p m` once and does not divide `a`, the equation fails
exactly if `a` is not a square modulo `p`. -/
theorem right {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {a b : ℤ} (m : ℤ) (e : b = p * m)
    (ha : ¬ (p : ℤ) ∣ a) (hm : ¬ (p : ℤ) ∣ m) :
    Fails (atPrime p hp) a b ↔ ¬ IsSquare (a : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := oneZero h2 (unit hm) (unit ha)
  rw [← map_intCast (PadicInt.toZMod (p := p)) a, ← leg_one, ← h, swap, fails_iff, e]
  push_cast
  exact Iff.rfl

/-- The two numbers may be exchanged. -/
theorem exchange (v : Place) (a b : ℤ) : Fails v a b ↔ Fails v b a := by
  rw [fails_iff, fails_iff, swap]

/-- The same at an odd prime that divides `a = p m` once and does not divide `b`. -/
theorem left {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {a b : ℤ} (m : ℤ) (e : a = p * m)
    (hb : ¬ (p : ℤ) ∣ b) (hm : ¬ (p : ℤ) ∣ m) :
    Fails (atPrime p hp) a b ↔ ¬ IsSquare (b : ZMod p) := by
  rw [exchange, right hp h2 m e hb hm]

/-- At 2 an equation with two odd numbers fails exactly if both leave the remainder 3 modulo 4. -/
theorem two_iff {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    Fails (atPrime 2) a b ↔ a % 4 = 3 ∧ b % 4 = 3 := by
  have red (c : ℤ) : r (c : ℤ_[2]) = ((c % 8 : ℤ) : ZMod 8) := by
    rw [r, map_intCast]; exact (ZMod.intCast_mod c 8).symm
  have val {c : ℤ} (hc : c % 2 = 1) : eps (c : ℤ_[2]) = if c % 4 = 3 then 1 else 0 := by
    have k : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
    rw [epsVal, red]
    rcases k with k | k | k | k <;> rw [k]
    · rw [ite_eq_right (show ¬ c % 4 = 3 by omega)]; decide
    · rw [ite_eq_left (show c % 4 = 3 by omega)]; decide
    · rw [ite_eq_right (show ¬ c % 4 = 3 by omega)]; decide
    · rw [ite_eq_left (show c % 4 = 3 by omega)]; decide
  have h := unitUnit (unit (p := 2) (a := a) (by omega)) (unit (p := 2) (a := b) (by omega))
  rw [val ha, val hb] at h
  push_cast at h
  rw [fails_iff]
  refine (not_congr (Eq.congr_left h)).trans ?_
  by_cases x : a % 4 = 3 <;> by_cases y : b % 4 = 3 <;> simp [x, y]

/-- A prime other than the primes of a list divides no product of numbers of the list. -/
theorem avoid {p : ℕ} (hp : p.Prime) (l : List ℕ) (hl : ∀ q ∈ l, q.Prime) (h : p ∉ l) {a : ℤ}
    (e : a.natAbs = l.prod) : ¬ (p : ℤ) ∣ a := by
  rw [Int.natCast_dvd, e, hp.prime.dvd_prod_iff]
  rintro ⟨q, hq, d⟩
  exact h ((Nat.prime_dvd_prime_iff_eq hp (hl q hq)).mp d ▸ hq)

/-- The equation with the numbers -1 and -1. -/
theorem minus_one_minus_one : {v | Fails v (-1) (-1)} = ({.infinite, atPrime 2} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_true ((two_iff (by norm_num) (by norm_num)).mpr (by norm_num))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [] (by norm_num) (by simp) (by norm_num))
      (avoid hp [] (by norm_num) (by simp) (by norm_num)))
      (by simp [h2])

/-- The equation with the numbers -1 and 3. -/
theorem minus_one_three : {v | Fails v (-1) (3)} = ({atPrime 2, atPrime 3} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_true ((two_iff (by norm_num) (by norm_num)).mpr (by norm_num))
        (by simp)
    by_cases h3 : p = 3
    · subst h3
      exact iff_of_true
        ((right hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [] (by norm_num) (by simp) (by norm_num))
      (avoid hp [3] (by norm_num) (by simp [h3]) (by norm_num)))
      (by simp [h2, h3])

/-- The equation with the numbers 3 and 5. -/
theorem three_five : {v | Fails v (3) (5)} = ({atPrime 3, atPrime 5} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_false ((two_iff (by norm_num) (by norm_num)).not.mpr (by norm_num))
        (by simp)
    by_cases h3 : p = 3
    · subst h3
      exact iff_of_true
        ((left hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    by_cases h5 : p = 5
    · subst h5
      exact iff_of_true
        ((right hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [3] (by norm_num) (by simp [h3]) (by norm_num))
      (avoid hp [5] (by norm_num) (by simp [h5]) (by norm_num)))
      (by simp [h3, h5])

/-- The equation with the numbers 5 and 3. -/
theorem five_three : {v | Fails v (5) (3)} = ({atPrime 3, atPrime 5} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_false ((two_iff (by norm_num) (by norm_num)).not.mpr (by norm_num))
        (by simp)
    by_cases h5 : p = 5
    · subst h5
      exact iff_of_true
        ((left hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    by_cases h3 : p = 3
    · subst h3
      exact iff_of_true
        ((right hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [5] (by norm_num) (by simp [h5]) (by norm_num))
      (avoid hp [3] (by norm_num) (by simp [h3]) (by norm_num)))
      (by simp [h3, h5])

/-- The equation with the numbers -7 and 3. -/
theorem minus_seven_three : {v | Fails v (-7) (3)} = ({atPrime 3, atPrime 7} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_false ((two_iff (by norm_num) (by norm_num)).not.mpr (by norm_num))
        (by simp)
    by_cases h7 : p = 7
    · subst h7
      exact iff_of_true
        ((left hp (by norm_num) (-1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    by_cases h3 : p = 3
    · subst h3
      exact iff_of_true
        ((right hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [7] (by norm_num) (by simp [h7]) (by norm_num))
      (avoid hp [3] (by norm_num) (by simp [h3]) (by norm_num)))
      (by simp [h3, h7])

/-- The equation with the numbers -1 and -3. -/
theorem minus_one_minus_three : {v | Fails v (-1) (-3)} = ({.infinite, atPrime 3} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_false ((two_iff (by norm_num) (by norm_num)).not.mpr (by norm_num))
        (by simp)
    by_cases h3 : p = 3
    · subst h3
      exact iff_of_true
        ((right hp (by norm_num) (-1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [] (by norm_num) (by simp) (by norm_num))
      (avoid hp [3] (by norm_num) (by simp [h3]) (by norm_num)))
      (by simp [h3])

/-- The equation with the numbers 3 and 7. -/
theorem three_seven : {v | Fails v (3) (7)} = ({atPrime 2, atPrime 7} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_true ((two_iff (by norm_num) (by norm_num)).mpr (by norm_num))
        (by simp)
    by_cases h3 : p = 3
    · subst h3
      exact iff_of_false
        ((left hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).not.mpr (by decide))
        (by simp)
    by_cases h7 : p = 7
    · subst h7
      exact iff_of_true
        ((right hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [3] (by norm_num) (by simp [h3]) (by norm_num))
      (avoid hp [7] (by norm_num) (by simp [h7]) (by norm_num)))
      (by simp [h2, h7])

/-- The equation with the numbers 5 and 7. -/
theorem five_seven : {v | Fails v (5) (7)} = ({atPrime 5, atPrime 7} : Set Place) := by
  ext v
  rw [Set.mem_ofPred_eq]
  cases v with
  | infinite => rw [infinite_iff]; simp
  | prime p =>
    obtain ⟨p, hp⟩ := p
    by_cases h2 : p = 2
    · subst h2
      exact iff_of_false ((two_iff (by norm_num) (by norm_num)).not.mpr (by norm_num))
        (by simp)
    by_cases h5 : p = 5
    · subst h5
      exact iff_of_true
        ((left hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    by_cases h7 : p = 7
    · subst h7
      exact iff_of_true
        ((right hp (by norm_num) (1) (by norm_num) (by norm_num) (by norm_num)).mpr (by decide))
        (by simp)
    exact iff_of_false (other hp h2 (avoid hp [5] (by norm_num) (by simp [h5]) (by norm_num))
      (avoid hp [7] (by norm_num) (by simp [h7]) (by norm_num)))
      (by simp [h5, h7])

/-- `3 ^ 2 = 2 + 7`, so the equation with the numbers 2 and 7 fails nowhere. -/
theorem two_seven : {v | Fails v 2 7} = (∅ : Set Place) := by
  ext v
  refine iff_of_false (fun h => ?_) (Set.notMem_empty v)
  exact one_ne_zero (h 1 1 3 (by push_cast; norm_num)).1

/-- The claim `m1`: for each pair the set of all places at which the equation fails. -/
theorem certificate :
    {v | Fails v (-1) (-1)} = {.infinite, atPrime 2} ∧
    {v | Fails v (-1) (3)} = {atPrime 2, atPrime 3} ∧
    {v | Fails v (3) (5)} = {atPrime 3, atPrime 5} ∧
    {v | Fails v (5) (3)} = {atPrime 3, atPrime 5} ∧
    {v | Fails v (-7) (3)} = {atPrime 3, atPrime 7} ∧
    {v | Fails v (-1) (-3)} = {.infinite, atPrime 3} ∧
    {v | Fails v (3) (7)} = {atPrime 2, atPrime 7} ∧
    {v | Fails v (5) (7)} = {atPrime 5, atPrime 7} ∧
    {v | Fails v 2 7} = ∅ :=
  ⟨minus_one_minus_one, minus_one_three, three_five, five_three,
    minus_seven_three, minus_one_minus_three, three_seven, five_seven, two_seven⟩

end Arche.Developments.NeverAlone.Claim1
