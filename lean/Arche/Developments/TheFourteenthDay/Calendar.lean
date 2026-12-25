import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Periodic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TheFourteenthDay

/-!
The calendar behind the date of Easter: the table of Dionysius Exiguus, the Julian week, the 532-year period, and the
two thirty-year lists of Verona. Written by an Opus 5.6 subagent.

Days of spring are counted from the day before 1 March. So `1` to `31` are the days of March, and `32` to `61` are the
days of April: day `d` of April has the number `31 + d`. The equinox of the tables, 21 March, is day `21`.

What is proved is about these tables and rules. That they are the historical ones is not a matter for Lean.
-/

/-! ### Definitions -/

/-- The date of the fourteenth day of the Easter moon in the year `y`, from the table of Dionysius Exiguus. It depends
only on the remainder of `y` by `19`; the entries stand in the order of the remainders `0` to `18`. -/
def moon14 (y : ℕ) : ℕ :=
  [31 + 5, 25, 31 + 13, 31 + 2, 22, 31 + 10, 30, 31 + 18, 31 + 7, 27, 31 + 15, 31 + 4, 24, 31 + 12, 31 + 1, 21,
    31 + 9, 29, 31 + 17].getD (y % 19) 0

/-- One running count of days in the Julian calendar: day `d` of spring in the year `y`. A year has `365` days, and one
more for each year divisible by `4`; its leap day falls before `1` March and so is already counted in `y / 4`. -/
def dayCount (y d : ℕ) : ℕ := 365 * y + y / 4 + d

/-- The day of the week of day `d` of spring in the Julian year `y`, with `0` for Sunday, `1` for Monday, up to `6` for
Saturday. No constant has to be added to the running count: see `weekday_eq_with_constant` and `weekday_anchor`. -/
def weekday (y d : ℕ) : ℕ := dayCount y d % 7

/-- Easter: the first Sunday strictly after the fourteenth day of the moon. If that day has the weekday `w`, this is
`7 - w` days later, so a whole week later if it is itself a Sunday. See `easter_isLeast` for the property. -/
def easter (y : ℕ) : ℕ := moon14 y + (7 - weekday y (moon14 y))

/-- The age of the moon on Easter day, where the day `moon14 y` has the age `14`. -/
def moonAge (y : ℕ) : ℕ := 14 + (easter y - moon14 y)

/-- The rule of the thirty-year lists: go back `11` days if this does not lead before the day `first`, and otherwise
go forward `19` days. For `first ≥ 1`, the only case used, cutting off negative differences at `0` changes nothing. -/
def next30 (first d : ℕ) : ℕ := if first ≤ d - 11 then d - 11 else d + 19

/-- The dates of the Jews in the list of Verona, in the year `328 + n`: they start at `11` March 328 and stay in the
thirty days from `2` to `31` March. -/
def jews : ℕ → ℕ
  | 0 => 11
  | n + 1 => next30 2 (jews n)

/-- The dates of the Christians in the list of Verona, in the year `328 + n`: they start at `10` April 328 and stay in
the thirty days from `21` March to `19` April. -/
def christians : ℕ → ℕ
  | 0 => 31 + 10
  | n + 1 => next30 21 (christians n)

/-! ### The week -/

/-- The usual constant `1721118` is a multiple of `7`, so leaving it out changes no weekday. -/
theorem weekday_eq_with_constant (y d : ℕ) : weekday y d = (365 * y + y / 4 + d + 1721118) % 7 := by
  unfold weekday dayCount; omega

/-- `11` April 532 is a Sunday. -/
theorem weekday_anchor : weekday 532 (31 + 11) = 0 := by decide +kernel

/-! ### 1. The table of the fourteenth moons -/

theorem moon14_mod (y : ℕ) : moon14 (y % 19) = moon14 y := by simp [moon14]

theorem moon14_succ_mod (y : ℕ) : moon14 (y % 19 + 1) = moon14 (y + 1) := by simp [moon14, Nat.add_mod]

/-- The rule of the table. If the remainder of the year by `19` is not `18`, the next date is `11` days earlier, or
`19` days later if `11` days earlier would be before `21` March. From remainder `18` to remainder `0` it is `12` days
earlier. -/
theorem moon14_succ (y : ℕ) :
    (y % 19 ≠ 18 → moon14 (y + 1) = if 21 ≤ moon14 y - 11 then moon14 y - 11 else moon14 y + 19) ∧
    (y % 19 = 18 → moon14 (y + 1) = moon14 y - 12) := by
  have key : ∀ r < 19,
      (r ≠ 18 → moon14 (r + 1) = if 21 ≤ moon14 r - 11 then moon14 r - 11 else moon14 r + 19) ∧
      (r = 18 → moon14 (r + 1) = moon14 r - 12) := by decide +kernel
  have h := key (y % 19) (Nat.mod_lt _ (by norm_num))
  rwa [moon14_mod, moon14_succ_mod] at h

/-- Every fourteenth moon lies between `21` March and `18` April. -/
theorem moon14_bounds (y : ℕ) : 21 ≤ moon14 y ∧ moon14 y ≤ 31 + 18 := by
  have key : ∀ r < 19, 21 ≤ moon14 r ∧ moon14 r ≤ 31 + 18 := by decide +kernel
  have h := key (y % 19) (Nat.mod_lt _ (by norm_num))
  rwa [moon14_mod] at h

/-! ### 2. Easter is a Sunday, on the days 15 to 21 of the moon -/

theorem easter_sunday (y : ℕ) : weekday y (easter y) = 0 := by
  unfold easter weekday dayCount; omega

/-- `easter y` is the first Sunday strictly after the fourteenth day of the moon. -/
theorem easter_isLeast (y : ℕ) : IsLeast {d | moon14 y < d ∧ weekday y d = 0} (easter y) := by
  refine ⟨⟨?_, easter_sunday y⟩, ?_⟩
  · unfold easter weekday; omega
  · rintro d ⟨h, h0⟩
    unfold easter weekday dayCount at *; omega

theorem moonAge_bounds (y : ℕ) : 15 ≤ moonAge y ∧ moonAge y ≤ 21 := by
  unfold moonAge easter weekday; omega

/-- Easter is never on the fourteenth day of the moon. -/
theorem easter_ne_moon14 (y : ℕ) : easter y ≠ moon14 y := by
  unfold easter weekday; omega

/-! ### 3. The period of 532 years -/

theorem moon14_add_532 (y : ℕ) : moon14 (y + 532) = moon14 y := by
  rw [← moon14_mod (y + 532), ← moon14_mod y]; congr 1; omega

theorem weekday_add_532 (y d : ℕ) : weekday (y + 532) d = weekday y d := by
  unfold weekday dayCount; omega

theorem easter_add_532 (y : ℕ) : easter (y + 532) = easter y := by
  simp only [easter, moon14_add_532, weekday_add_532]

theorem easter_mod (y : ℕ) : easter (y % 532) = easter y :=
  Function.Periodic.map_mod_nat easter_add_532 y

/-- The date of Easter repeats after `p` years, for all years, exactly if `532` divides `p`. -/
theorem easter_periodic_iff (p : ℕ) : (∀ y, easter (y + p) = easter y) ↔ 532 ∣ p := by
  have key : ∀ r < 532, (∀ y < 40, easter (y + r) = easter y) → r = 0 := by decide +kernel
  constructor
  · intro h
    refine Nat.dvd_of_mod_eq_zero (key (p % 532) (Nat.mod_lt _ (by norm_num)) fun y _ => ?_)
    rw [← h y, ← easter_mod (y + p % 532), ← easter_mod (y + p), Nat.add_mod_mod]
  · rintro ⟨k, rfl⟩ y
    rw [← easter_mod (y + 532 * k), Nat.add_mul_mod_self_left, easter_mod]

/-- `532` is the least positive period of the date of Easter. -/
theorem easter_least_period : IsLeast {p | 0 < p ∧ ∀ y, easter (y + p) = easter y} 532 :=
  ⟨⟨by norm_num, easter_add_532⟩, fun p hp => Nat.le_of_dvd hp.1 ((easter_periodic_iff p).1 hp.2)⟩

/-! ### 4. The 35 dates of Easter -/

/-- The dates on which Easter falls in some year are exactly those from `22` March to `25` April. -/
theorem easter_dates (d : ℕ) : (∃ y, easter y = d) ↔ 22 ≤ d ∧ d ≤ 31 + 25 := by
  constructor
  · rintro ⟨y, rfl⟩
    have h := moon14_bounds y
    unfold easter weekday; omega
  · rintro ⟨h1, h2⟩
    have key : ∀ d < 57, 22 ≤ d → ∃ y < 532, easter y = d := by decide +kernel
    obtain ⟨y, -, hy⟩ := key d (by omega) h1
    exact ⟨y, hy⟩

/-- There are `35` such dates. -/
theorem card_easter_dates : (Finset.Icc 22 (31 + 25)).card = 35 := by decide +kernel

/-! ### 5. The weekdays of the fourteenth moon in 532 years -/

/-- In any `532` consecutive years, the fourteenth day of the moon falls on each of the seven weekdays `k` in exactly
`76` years. -/
theorem card_moon14_weekday (a k : ℕ) (hk : k < 7) :
    ((Finset.Ico a (a + 532)).filter fun y => weekday y (moon14 y) = k).card = 76 := by
  rw [Nat.filter_Ico_card_eq_of_periodic a 532 (fun y => weekday y (moon14 y) = k)
    (fun y => by simp only [moon14_add_532, weekday_add_532])]
  have key : ∀ k < 7, Nat.count (fun y => weekday y (moon14 y) = k) 532 = 76 := by decide +kernel
  exact key k hk

/-- In any `532` consecutive years, the fourteenth day of the moon is a Sunday in exactly `76` years. -/
theorem card_moon14_sunday (a : ℕ) :
    ((Finset.Ico a (a + 532)).filter fun y => weekday y (moon14 y) = 0).card = 76 :=
  card_moon14_weekday a 0 (by norm_num)

theorem seven_times_76 : 76 * 7 = 532 := by norm_num

/-! ### 6. The years 532 to 626 -/

/-- In every year, the moon of Easter day has the age `21` exactly if the fourteenth day is a Sunday. -/
theorem moonAge_eq_21_iff (y : ℕ) : moonAge y = 21 ↔ weekday y (moon14 y) = 0 := by
  unfold moonAge easter weekday; omega

/-- The years from `532` to `626` in which the fourteenth day of the moon is a Sunday. -/
theorem sundays_532_626 :
    ((Finset.Icc 532 626).filter fun y => weekday y (moon14 y) = 0) =
      {546, 550, 553, 566, 573, 577, 593, 597, 617, 621} := by decide +kernel

/-- There are `10` of them among these `95` years. -/
theorem card_sundays_532_626 :
    ((Finset.Icc 532 626).filter fun y => weekday y (moon14 y) = 0).card = 10 := by decide +kernel

/-- So there are `10` years from `532` to `626` in which the moon of Easter day has the age `21`. -/
theorem card_moonAge_21_532_626 : ((Finset.Icc 532 626).filter fun y => moonAge y = 21).card = 10 := by
  decide +kernel

/-! ### 7. The year 581 -/

/-- In 581 the fourteenth day of the moon is `4` April, Easter is `6` April, and the moon has the age `16`. -/
theorem year_581 : moon14 581 = 31 + 4 ∧ easter 581 = 31 + 6 ∧ moonAge 581 = 16 := by decide +kernel

/-! ### 8. The lists of Verona -/

/-- The dates of the Jews in the `16` years from 328 to 343, all in March. -/
theorem jews_list :
    (List.range 16).map jews = [11, 30, 19, 8, 27, 16, 5, 24, 13, 2, 21, 10, 29, 18, 7, 26] := by decide +kernel

/-- The dates of the Christians in the `30` years from 328 to 357: `31 + d` is day `d` of April, the others are in
March. -/
theorem christians_list :
    (List.range 30).map christians =
      [31 + 10, 30, 31 + 18, 31 + 7, 27, 31 + 15, 31 + 4, 24, 31 + 12, 31 + 1, 21, 31 + 9, 29, 31 + 17, 31 + 6, 26,
        31 + 14, 31 + 3, 23, 31 + 11, 31, 31 + 19, 31 + 8, 28, 31 + 16, 31 + 5, 25, 31 + 13, 31 + 2, 22] := by
  decide +kernel

theorem jews_add_30 (n : ℕ) : jews (n + 30) = jews n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact congrArg (next30 2) ih

theorem christians_add_30 (n : ℕ) : christians (n + 30) = christians n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact congrArg (next30 21) ih

theorem jews_mod (n : ℕ) : jews (n % 30) = jews n := Function.Periodic.map_mod_nat jews_add_30 n

theorem christians_mod (n : ℕ) : christians (n % 30) = christians n :=
  Function.Periodic.map_mod_nat christians_add_30 n

/-- The dates of the Jews stay between `2` and `31` March. -/
theorem jews_bounds (n : ℕ) : 2 ≤ jews n ∧ jews n ≤ 31 := by
  have key : ∀ r < 30, 2 ≤ jews r ∧ jews r ≤ 31 := by decide +kernel
  have h := key (n % 30) (Nat.mod_lt _ (by norm_num))
  rwa [jews_mod] at h

/-- The dates of the Christians stay between `21` March and `19` April. -/
theorem christians_bounds (n : ℕ) : 21 ≤ christians n ∧ christians n ≤ 31 + 19 := by
  have key : ∀ r < 30, 21 ≤ christians r ∧ christians r ≤ 31 + 19 := by decide +kernel
  have h := key (n % 30) (Nat.mod_lt _ (by norm_num))
  rwa [christians_mod] at h

/-- The two dates agree if that of the Jews is `21` March or later; otherwise the Christians are `30` days later. -/
theorem christians_eq (n : ℕ) : christians n = if 21 ≤ jews n then jews n else jews n + 30 := by
  have key : ∀ r < 30, christians r = if 21 ≤ jews r then jews r else jews r + 30 := by decide +kernel
  have h := key (n % 30) (Nat.mod_lt _ (by norm_num))
  rwa [jews_mod, christians_mod] at h

/-- The dates of the Jews repeat after `p` years, for all years, exactly if `30` divides `p`. -/
theorem jews_periodic_iff (p : ℕ) : (∀ n, jews (n + p) = jews n) ↔ 30 ∣ p := by
  have key : ∀ r < 30, jews r = jews 0 → r = 0 := by decide +kernel
  constructor
  · intro h
    refine Nat.dvd_of_mod_eq_zero (key (p % 30) (Nat.mod_lt _ (by norm_num)) ?_)
    rw [jews_mod, ← h 0, Nat.zero_add]
  · rintro ⟨k, rfl⟩ n
    rw [← jews_mod (n + 30 * k), Nat.add_mul_mod_self_left, jews_mod]

/-- The dates of the Christians repeat after `p` years, for all years, exactly if `30` divides `p`. -/
theorem christians_periodic_iff (p : ℕ) : (∀ n, christians (n + p) = christians n) ↔ 30 ∣ p := by
  have key : ∀ r < 30, christians r = christians 0 → r = 0 := by decide +kernel
  constructor
  · intro h
    refine Nat.dvd_of_mod_eq_zero (key (p % 30) (Nat.mod_lt _ (by norm_num)) ?_)
    rw [christians_mod, ← h 0, Nat.zero_add]
  · rintro ⟨k, rfl⟩ n
    rw [← christians_mod (n + 30 * k), Nat.add_mul_mod_self_left, christians_mod]

/-! ### 9. Two dates between one 21 March and the next -/

/-- The dates of the Jews for 332 and 333 are `27` March and `16` March, and on the running count of days both lie in
the stretch from `21` March 332, included, to `21` March 333, excluded. -/
theorem two_in_one_year :
    jews 4 = 27 ∧ jews 5 = 16 ∧
    dayCount 332 (jews 4) ∈ Set.Ico (dayCount 332 21) (dayCount 333 21) ∧
    dayCount 333 (jews 5) ∈ Set.Ico (dayCount 332 21) (dayCount 333 21) := by
  simp only [Set.mem_Ico]; decide +kernel

/-! ### 10. Thirty years and nineteen years against the moon -/

/-- With a month of `29.530588` days and a year of `365.25` days, `30` years differ from `371` months by more than
`1.6` days. -/
theorem thirty_year_error : |(30 : ℚ) * 365.25 - 371 * 29.530588| > 1.6 := by
  rw [abs_of_pos] <;> norm_num

/-- With the same month and year, `19` years differ from `235` months by less than `0.07` days. -/
theorem nineteen_year_error : |(19 : ℚ) * 365.25 - 235 * 29.530588| < 0.07 := by
  rw [abs_of_pos] <;> norm_num

end Arche.Developments.TheFourteenthDay
