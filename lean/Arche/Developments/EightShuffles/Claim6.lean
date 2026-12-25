import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.OfDigits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.EightShuffles.Claim6

/-!
Certificate for the claim `m6` of `dev.grp.permutations.cycle-decomposition.eight-shuffles`, stated
in the problem "The digits of a fraction".

`Real.digits x 10 i` is Mathlib's decimal digit number `i + 1` after the point of a real number `x`
with `0 ≤ x < 1`: the last digit of the whole part of `10 ^ (i + 1) x`.
-/

/-- The remainders in the long division of `a` by `p`: `r_0 = a`, and `r_(i+1)` is the remainder
of `10 r_i` on division by `p`. -/
def rem (p a : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => 10 * rem p a i % p

/-- The digits in the long division of `a` by `p`: `d_i` is the quotient of `10 r_i` by `p`. -/
def dig (p a i : ℕ) : ℕ := 10 * rem p a i / p

/-- The numbers `1, ..., p - 1`. -/
abbrev Rem (p : ℕ) : Type := {r : ℕ // 1 ≤ r ∧ r < p}

/-- `ρ` sends every remainder `r` to the next one in the long division, the remainder of `10 r`. -/
def IsStep {p : ℕ} (ρ : Equiv.Perm (Rem p)) : Prop := ∀ x : Rem p, (ρ x : ℕ) = 10 * x % p

/-- `r_i` is the remainder of `10 ^ i a`. -/
theorem rem_eq {p a : ℕ} (ha : a < p) (i : ℕ) : rem p a i = 10 ^ i * a % p := by
  induction i with
  | zero => simp [rem, Nat.mod_eq_of_lt ha]
  | succ i ih =>
    rw [rem, ih, Nat.mul_mod_mod, pow_succ', mul_assoc]

/-- The remainders are smaller than `p`. -/
theorem rem_lt {p a : ℕ} (ha : a < p) (i : ℕ) : rem p a i < p := by
  rw [rem_eq ha]
  exact Nat.mod_lt _ (by omega)

/-- After `m` steps the division goes on as if it began with `r_m`. -/
theorem rem_add (p a m i : ℕ) : rem p a (i + m) = rem p (rem p a m) i := by
  induction i with
  | zero => simp [rem]
  | succ i ih =>
    rw [Nat.succ_add]
    change 10 * rem p a (i + m) % p = 10 * rem p (rem p a m) i % p
    rw [ih]

/-- The same for the digits. -/
theorem dig_add (p a m i : ℕ) : dig p a (i + m) = dig p (rem p a m) i := by
  rw [dig, rem_add, dig]

/-- The quotients of the long division are the decimal digits of `a / p`. -/
theorem digits_eq {p a : ℕ} (ha : a < p) (i : ℕ) :
    ((Real.digits ((a : ℝ) / p) 10 i : Fin 10) : ℕ) = dig p a i := by
  have hp : 0 < p := by omega
  have h1 : (a : ℝ) / p * (10 : ℕ) ^ (i + 1) = ((10 ^ (i + 1) * a : ℕ) : ℝ) / (p : ℕ) := by
    push_cast
    ring
  have h2 : ((Real.digits ((a : ℝ) / p) 10 i : Fin 10) : ℕ) =
      ⌊(a : ℝ) / p * (10 : ℕ) ^ (i + 1)⌋₊ % 10 := rfl
  rw [h2, h1, Nat.floor_div_eq_div, dig, rem_eq ha]
  have h3 : 10 ^ (i + 1) * a = p * (10 * (10 ^ i * a / p)) + 10 * (10 ^ i * a % p) := by
    have := Nat.div_add_mod (10 ^ i * a) p
    calc 10 ^ (i + 1) * a = 10 * (10 ^ i * a) := by ring
      _ = 10 * (p * (10 ^ i * a / p) + 10 ^ i * a % p) := by rw [this]
      _ = _ := by ring
  rw [h3, Nat.mul_add_div hp, Nat.mul_add_mod, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt (10 ^ i * a) hp
  omega

/-- Two divisions by `p` with the same digits begin with the same remainder. -/
theorem eq_of_dig_eq {p a b : ℕ} (ha : a < p) (hb : b < p) (h : ∀ i, dig p a i = dig p b i) :
    a = b := by
  have key : ∀ i : ℕ, (10 : ℤ) ^ i * (a - b) = rem p a i - rem p b i := by
    intro i
    induction i with
    | zero => simp [rem]
    | succ i ih =>
      have h1 : (p : ℤ) * dig p a i + rem p a (i + 1) = 10 * rem p a i := by
        exact_mod_cast Nat.div_add_mod (10 * rem p a i) p
      have h2 : (p : ℤ) * dig p b i + rem p b (i + 1) = 10 * rem p b i := by
        exact_mod_cast Nat.div_add_mod (10 * rem p b i) p
      rw [h i] at h1
      rw [pow_succ']
      linear_combination 10 * ih + h2 - h1
  have h1 := key p
  have h2 := rem_lt ha p
  have h3 := rem_lt hb p
  have h4 : (p : ℤ) < 10 ^ p := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 10)
  rcases lt_trichotomy (a : ℤ) b with hab | hab | hab
  · nlinarith
  · exact_mod_cast hab
  · nlinarith

section

variable {p : ℕ}

/-- `r_m = a` exactly when `p` divides `10 ^ m - 1`. -/
theorem rem_eq_self_iff (hp : p.Prime) {a : ℕ} (h0 : 0 < a) (ha : a < p) (m : ℕ) :
    rem p a m = a ↔ p ∣ 10 ^ m - 1 := by
  have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : rem p a m = a ↔ a ≡ 10 ^ m * a [MOD p] := by
    rw [rem_eq ha, Nat.ModEq, Nat.mod_eq_of_lt ha, eq_comm]
  rw [h1, Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left a h10), ← Nat.sub_one_mul, hp.dvd_mul]
  exact or_iff_left (Nat.not_dvd_of_pos_of_lt h0 ha)

/-- The digits repeat after `m` steps exactly when `p` divides `10 ^ m - 1`. -/
theorem period_iff (hp : p.Prime) {a : ℕ} (h0 : 0 < a) (ha : a < p) (m : ℕ) :
    (∀ i, dig p a (i + m) = dig p a i) ↔ p ∣ 10 ^ m - 1 := by
  rw [← rem_eq_self_iff hp h0 ha m]
  constructor
  · intro h
    exact eq_of_dig_eq (rem_lt ha m) ha fun i => by rw [← dig_add, h]
  · intro h i
    rw [dig_add, h]

/-- A prime other than 2 and 5 does not divide 10. -/
theorem not_dvd_ten (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) : ¬ p ∣ 10 := fun h =>
  (hp.dvd_mul.1 (show p ∣ 2 * 5 from h)).elim
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h))
    fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h)

/-- `p` divides `10 ^ m - 1` exactly when the order of `10` modulo `p` divides `m`. -/
theorem dvd_iff (m : ℕ) : p ∣ 10 ^ m - 1 ↔ orderOf (10 : ZMod p) ∣ m := by
  have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' h10, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact eq_comm

instance : Finite (Rem p) := (Set.finite_Ico 1 p).to_subtype

/-- The step of the long division is a permutation of `1, ..., p - 1`. -/
theorem exists_step (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    ∃ ρ : Equiv.Perm (Rem p), IsStep ρ := by
  have h10 := not_dvd_ten hp h2 h5
  have hmem : ∀ x : Rem p, 1 ≤ 10 * (x : ℕ) % p ∧ 10 * (x : ℕ) % p < p := by
    refine fun x => ⟨Nat.pos_of_ne_zero fun h => ?_, Nat.mod_lt _ hp.pos⟩
    exact (hp.dvd_mul.1 (Nat.dvd_of_mod_eq_zero h)).elim h10
      (Nat.not_dvd_of_pos_of_lt x.2.1 x.2.2)
  let f : Rem p → Rem p := fun x => ⟨10 * x % p, hmem x⟩
  have hf : Function.Injective f := by
    intro x y h
    have h' : 10 * (x : ℕ) ≡ 10 * y [MOD p] := congrArg Subtype.val h
    have h3 := Nat.ModEq.cancel_left_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).2 h10) h'
    exact Subtype.ext (h3.eq_of_lt_of_lt x.2.2 y.2.2)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun x => rfl⟩

/-- The remainders of the division of `x` by `p` are the journey of `x`. -/
theorem step_pow {ρ : Equiv.Perm (Rem p)} (hρ : IsStep ρ) (x : Rem p) (i : ℕ) :
    ((ρ ^ i) x : ℕ) = rem p x i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hρ, ih, rem]

/-- If the division of `x` comes to `y`, both lie on one cycle. -/
theorem sameCycle_of_rem {ρ : Equiv.Perm (Rem p)} (hρ : IsStep ρ) {x y : Rem p} (i : ℕ)
    (h : rem p x i = y) : ρ.SameCycle x y :=
  ⟨i, by rw [zpow_natCast]; exact Subtype.ext ((step_pow hρ x i).trans h)⟩

end

/-- In the division of 1 by 7 all of `1, ..., 6` occur. -/
theorem seven (b : ℕ) (h1 : 1 ≤ b) (h2 : b < 7) : ∃ i < 6, rem 7 1 i = b := by
  interval_cases b <;> decide

/-- In the division of 1 by 13 or in that of 2 by 13 every one of `1, ..., 12` occurs. -/
theorem thirteen (b : ℕ) (h1 : 1 ≤ b) (h2 : b < 13) :
    (∃ i < 6, rem 13 1 i = b) ∨ ∃ i < 6, rem 13 2 i = b := by
  interval_cases b <;> decide

/-- In the division of 1 by 13 the remainder 2 does not occur. -/
theorem thirteen_ne (i : ℕ) : rem 13 1 i ≠ 2 := by
  have h : rem 13 1 i ∈ ({1, 10, 9, 12, 3, 4} : Finset ℕ) := by
    induction i with
    | zero => decide
    | succ i ih =>
      have step : ∀ r ∈ ({1, 10, 9, 12, 3, 4} : Finset ℕ),
          10 * r % 13 ∈ ({1, 10, 9, 12, 3, 4} : Finset ℕ) := by decide
      exact step _ ih
  intro h2
  rw [h2] at h
  exact absurd h (by decide)

/-- The claim `m6`. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
      -- the quotient `d_i` is the decimal digit `i + 1` of `a / p`
      (∀ a : ℕ, 0 < a → a < p → ∀ i : ℕ,
        ((Real.digits ((a : ℝ) / p) 10 i : Fin 10) : ℕ) = dig p a i) ∧
      -- the digits repeat after `m` steps exactly when `p` divides `10 ^ m - 1`
      (∀ a : ℕ, 0 < a → a < p → ∀ m : ℕ, 1 ≤ m →
        ((∀ i, dig p a (i + m) = dig p a i) ↔ p ∣ 10 ^ m - 1)) ∧
      -- the least period is the same for all `a`, and it divides `p - 1`
      (∃ L : ℕ, L ∣ p - 1 ∧ ∀ a : ℕ, 0 < a → a < p →
        IsLeast {m : ℕ | 1 ≤ m ∧ ∀ i, dig p a (i + m) = dig p a i} L) ∧
      -- the step from one remainder to the next is a permutation of `1, ..., p - 1`, and the
      -- remainders in the division of `x` are the journey of `x`
      (∃ ρ : Equiv.Perm (Rem p), IsStep ρ) ∧
      (∀ ρ : Equiv.Perm (Rem p), IsStep ρ → ∀ (x : Rem p) (i : ℕ),
        ((ρ ^ i) x : ℕ) = rem p x i)) ∧
    -- for `p = 7` and `p = 13` the least period is 6
    (∀ a : ℕ, 0 < a → a < 7 →
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ i, dig 7 a (i + m) = dig 7 a i} 6) ∧
    (∀ a : ℕ, 0 < a → a < 13 →
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ i, dig 13 a (i + m) = dig 13 a i} 6) ∧
    -- for `p = 7` all remainders lie on one cycle
    (∀ ρ : Equiv.Perm (Rem 7), IsStep ρ → ∀ x y : Rem 7, ρ.SameCycle x y) ∧
    -- for `p = 13` there are exactly two cycles, that of 1 and that of 2
    (∀ ρ : Equiv.Perm (Rem 13), IsStep ρ →
      ¬ ρ.SameCycle ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
      ∀ x : Rem 13, ρ.SameCycle ⟨1, by decide⟩ x ∨ ρ.SameCycle ⟨2, by decide⟩ x) := by
  have least : ∀ (p : ℕ) (_ : p.Prime) (L : ℕ) (_ : 1 ≤ L) (_ : p ∣ 10 ^ L - 1)
      (_ : ∀ m, 1 ≤ m → p ∣ 10 ^ m - 1 → L ≤ m) (a : ℕ), 0 < a → a < p →
      IsLeast {m : ℕ | 1 ≤ m ∧ ∀ i, dig p a (i + m) = dig p a i} L :=
    fun p hp L hL hd hmin a h0 ha => ⟨⟨hL, (period_iff hp h0 ha L).2 hd⟩,
      fun m hm => hmin m hm.1 ((period_iff hp h0 ha m).1 hm.2)⟩
  refine ⟨fun p hp h2 h5 => ⟨fun a _ ha i => digits_eq ha i,
      fun a h0 ha m _ => period_iff hp h0 ha m, ?_, exists_step hp h2 h5,
      fun ρ hρ => step_pow hρ⟩, ?_, ?_, ?_, ?_⟩
  · have := Fact.mk hp
    have h10 : (10 : ZMod p) ≠ 0 := fun h =>
      not_dvd_ten hp h2 h5 ((ZMod.natCast_eq_zero_iff 10 p).1 (by exact_mod_cast h))
    have hd : orderOf (10 : ZMod p) ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h10)
    have hpos : 0 < orderOf (10 : ZMod p) :=
      Nat.pos_of_dvd_of_pos hd (by have := hp.two_le; omega)
    exact ⟨_, hd, least p hp _ hpos ((dvd_iff _).2 dvd_rfl)
      fun m hm h => Nat.le_of_dvd hm ((dvd_iff m).1 h)⟩
  · refine least 7 (by decide) 6 (by decide) (by decide) fun m hm h => ?_
    by_contra hlt
    have hlt' : m < 6 := by omega
    interval_cases m <;> revert h <;> decide
  · refine least 13 (by decide) 6 (by decide) (by decide) fun m hm h => ?_
    by_contra hlt
    have hlt' : m < 6 := by omega
    interval_cases m <;> revert h <;> decide
  · intro ρ hρ x y
    have key : ∀ z : Rem 7, ρ.SameCycle ⟨1, by decide⟩ z := fun z => by
      obtain ⟨i, -, hi⟩ := seven z z.2.1 z.2.2
      exact sameCycle_of_rem hρ i hi
    exact (key x).symm.trans (key y)
  · intro ρ hρ
    refine ⟨fun h => ?_, fun x => ?_⟩
    · obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      exact thirteen_ne i ((step_pow hρ _ i).symm.trans (congrArg Subtype.val hi))
    · rcases thirteen x x.2.1 x.2.2 with ⟨i, -, hi⟩ | ⟨i, -, hi⟩
      · exact Or.inl (sameCycle_of_rem hρ i hi)
      · exact Or.inr (sameCycle_of_rem hρ i hi)

end Arche.Developments.EightShuffles.Claim6
