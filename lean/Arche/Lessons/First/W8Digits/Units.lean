import Arche.Lessons.First.W8Division.Congruences
import Arche.Lessons.First.W8Digits.Expansion

/-! # Division among the `p`-adic integers -/

namespace Arche.Lessons.First.W8Digits.Units

open Arche.Lessons.First.W8Digits.System Arche.Lessons.First.W8Digits.Expansion Finset
open Arche.Lessons.First.W8Division.Congruences (linear_congruence)

/-- `x` is a unit: there is `z` with `x z = 1`. -/
def Unit {g : ℕ} (x : Adic g) : Prop := ∃ z : Adic g, x * z = 1

variable {p : ℕ} [hp : Fact p.Prime]

/-- A prime number is at least two, so it may be the base. -/
instance primeBase : p.AtLeastTwo := ⟨hp.out.two_le⟩

omit hp in
/-- The remainder modulo `p` is the last digit. -/
theorem rem_one {x : Adic p} {a : ℕ → ℤ} (h : IsExpansion x a) : rem x 1 = a 0 := by
  simp [h.2]

omit hp in
/-- A nonzero digit is not divisible by `p`. -/
theorem digit_not_dvd {c : ℤ} (h : 0 ≤ c ∧ c < p) : (p : ℤ) ∣ c ↔ c = 0 :=
  ⟨fun d => Int.eq_zero_of_dvd_of_nonneg_of_lt h.1 h.2 d, fun h => h ▸ dvd_zero _⟩

/-- Step 1. There is `z` with `x z = 1` if and only if `a₀ ≠ 0`. -/
theorem step1 {x : Adic p} {a : ℕ → ℤ} (h : IsExpansion x a) : Unit x ↔ a 0 ≠ 0 := by
  have h2 := two_le (g := p)
  constructor
  · -- modulo `p` the product of `a₀` and an integer is `1`
    rintro ⟨z, hz⟩ h0
    have := (calculation x z 0 1).2.1
    rw [hz, rem_one h, h0, zero_mul, Int.zero_emod,
      rem_eq (x := 1) (r := 1) (by simp) (by norm_num) (by rw [pow_one]; omega)] at this
    exact one_ne_zero this
  · intro h0
    -- `rₙ` and `p ^ n` are coprime
    have cop : ∀ n, IsCoprime (rem x n) ((p : ℤ) ^ n) := by
      rintro (_ | n)
      · rw [pow_zero]; exact isCoprime_one_right
      · refine (IsCoprime.symm ?_).pow_right
        refine (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr fun d => h0 ?_
        have e := rem_of_le x (Nat.le_add_left 1 n)
        rw [rem_one h, pow_one] at e
        exact (digit_not_dvd (h.1 0)).mp (e.dvd_iff.mp d)
    -- the inverse `sₙ` modulo `p ^ n`
    have ex : ∀ n, ∃ s : ℤ, rem x n * s ≡ 1 [ZMOD (p : ℤ) ^ n] := fun n =>
      (linear_congruence (pos_pow (g := p) n) 1 (rem x n)).2.2.1.mpr (cop n)
    choose s hs using ex
    have fit : ∀ n, s (n + 1) ≡ s n [ZMOD (p : ℤ) ^ n] := fun n => by
      refine ((linear_congruence (pos_pow (g := p) n) 1 (rem x n)).2.2.2 _ (hs n) _).mp ?_
      exact ((rem_succ x n).symm.mul_right _).trans ((hs (n + 1)).of_dvd (pow_dvd_pow _ n.le_succ))
    refine ⟨mk s fit, ext_cls fun n => ?_⟩
    rw [map_mul, cls_mk, ← cast_rem, ← Int.cast_mul, map_one, ← Int.cast_one]
    exact cast_eq_iff.mpr (hs n)

omit hp in
/-- The number with the digits `… a (v + 1), a v` has the remainders `r (n + v) / p ^ v`. -/
theorem shift {x u : Adic p} {a : ℕ → ℤ} {v : ℕ} (h : IsExpansion x a) (h0 : ∀ i < v, a i = 0)
    (hu : IsExpansion u fun i => a (v + i)) (n : ℕ) : rem x (v + n) = (p : ℤ) ^ v * rem u n := by
  rw [h.2, hu.2, sum_range_add, mul_sum,
    sum_eq_zero fun i hi => by rw [h0 i (mem_range.mp hi), zero_mul], zero_add]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

/-- Step 2. If `a v` is the first digit that is not `0`, then `x = p ^ v * u` for a unit `u`. -/
theorem step2 {x : Adic p} {a : ℕ → ℤ} {v : ℕ} (h : IsExpansion x a) (h0 : ∀ i < v, a i = 0)
    (hv : a v ≠ 0) : ∃ u : Adic p, Unit u ∧ x = (p : Adic p) ^ v * u := by
  obtain ⟨u, hu, -⟩ := Expansion.step2 (g := p) (a := fun i => a (v + i)) fun i => h.1 (v + i)
  refine ⟨u, (step1 hu).mpr hv, ext_cls fun n => ?_⟩
  -- `p ^ v * u ≡ r (n + v) ≡ r n ≡ x` modulo `p ^ n`
  have e := cast_eq_iff.mpr (rem_of_le x (Nat.le_add_left n v))
  rw [shift h h0 hu, cast_rem] at e
  rw [← e]
  push_cast
  rw [cast_rem, map_mul, map_pow, map_natCast]

/-- If `x = p ^ w * u` with a unit `u`, then exactly `w` zeros stand at the right end of `x`: the
remainder modulo `p ^ w` is `0`, and modulo `p ^ (w + 1)` it is `p ^ w` times the last digit. -/
theorem zeros {x u : Adic p} {w : ℕ} (hu : Unit u) (hx : x = (p : Adic p) ^ w * u) :
    (∀ i ≤ w, rem x i = 0) ∧ rem x (w + 1) ≠ 0 := by
  have c : ∀ n, cls n x = (((p : ℤ) ^ w * rem u n : ℤ) : ZMod (p ^ n)) := fun n => by
    rw [hx, map_mul, map_pow, map_natCast]
    push_cast
    rw [cast_rem]
  constructor
  · intro i hi
    refine rem_eq ((c i).trans (cast_eq_iff.mpr ?_)) le_rfl (pos_pow i)
    exact Int.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hi).mul_right _)
  · obtain ⟨b, hb, -⟩ := Expansion.step1 u
    have hb0 := (step1 hb).mp hu
    have r : rem x (w + 1) = (p : ℤ) ^ w * b 0 := by
      refine rem_eq ((c (w + 1)).trans (cast_eq_iff.mpr ?_))
        (mul_nonneg (pos_pow w).le (hb.1 0).1) ?_
      · have := (rem_of_le u (Nat.le_add_left 1 w)).mul_left' (c := (p : ℤ) ^ w)
        rwa [pow_one, ← pow_succ, rem_one hb] at this
      · rw [pow_succ]
        exact mul_lt_mul_of_pos_left (hb.1 0).2 (pos_pow w)
    rw [r]
    exact mul_ne_zero (pos_pow w).ne' hb0

/-- The digits that belong to the zeros. -/
theorem zeros_digits {x : Adic p} {a : ℕ → ℤ} {w : ℕ} (h : IsExpansion x a)
    (z : (∀ i ≤ w, rem x i = 0) ∧ rem x (w + 1) ≠ 0) : (∀ i < w, a i = 0) ∧ a w ≠ 0 := by
  refine ⟨fun i hi => ?_, fun e => z.2 ?_⟩
  · have := h.succ i
    rw [z.1 i hi.le, z.1 (i + 1) hi, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (pos_pow i).ne'
  · have := h.succ w
    rwa [e, z.1 w le_rfl, zero_mul, sub_zero] at this

/-- `p ^ v` may be cancelled: `p ^ (v + n)` divides `p ^ v` times the difference of the
remainders modulo `p ^ (v + n)`. -/
theorem cancel {u t : Adic p} {v : ℕ} (h : (p : Adic p) ^ v * u = (p : Adic p) ^ v * t) :
    u = t := by
  refine ext_cls fun n => ?_
  have e : (((p : ℤ) ^ v * rem u (v + n) : ℤ) : ZMod (p ^ (v + n))) =
      (((p : ℤ) ^ v * rem t (v + n) : ℤ) : ZMod (p ^ (v + n))) := by
    have := congrArg (cls (v + n)) h
    rw [map_mul, map_mul, map_pow, map_natCast] at this
    push_cast
    rwa [cast_rem, cast_rem]
  have d := (cast_eq_iff.mp e).dvd
  rw [← mul_sub, pow_add] at d
  have m : rem u (v + n) ≡ rem t (v + n) [ZMOD (p : ℤ) ^ n] :=
    Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left (pos_pow v).ne' d)
  have le := Nat.le_add_left n v
  rw [← cast_rem, ← cast_rem]
  exact cast_eq_iff.mpr (((rem_of_le u le).symm.trans m).trans (rem_of_le t le))

/-- Step 3. If `a v` is the first digit that is not `0` and `x = p ^ v * u = p ^ w * u'` with units
`u` and `u'`, then `w = v` and `u' = u`. -/
theorem step3 {x u u' : Adic p} {a : ℕ → ℤ} {v w : ℕ} (h : IsExpansion x a)
    (h0 : ∀ i < v, a i = 0) (hv : a v ≠ 0) (hx : x = (p : Adic p) ^ v * u)
    (hu' : Unit u') (hx' : x = (p : Adic p) ^ w * u') : w = v ∧ u' = u := by
  obtain ⟨h0', hw⟩ := zeros_digits h (zeros hu' hx')
  have e : w = v := by
    rcases lt_trichotomy w v with l | l | l
    · exact absurd (h0 w l) hw
    · exact l
    · exact absurd (h0' v l) hv
  subst e
  exact ⟨rfl, cancel (hx'.symm.trans hx)⟩

/-- A number other than zero has a first digit that is not zero. -/
theorem first {x : Adic p} {a : ℕ → ℤ} (h : IsExpansion x a) (hx : x ≠ 0) :
    ∃ v, (∀ i < v, a i = 0) ∧ a v ≠ 0 := by
  classical
  have : ∃ v, a v ≠ 0 := by
    by_contra! c
    refine hx (ext_cls fun n => ?_)
    rw [← cast_rem, h.2, sum_eq_zero fun i _ => by rw [c i, zero_mul], Int.cast_zero, map_zero]
  exact ⟨Nat.find this, fun i hi => not_not.mp (Nat.find_min this hi), Nat.find_spec this⟩

/-- Step 4. If `x ≠ 0` and `y ≠ 0`, then `x y ≠ 0`. -/
theorem step4 {x y : Adic p} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨a, ha, -⟩ := Expansion.step1 x
  obtain ⟨b, hb, -⟩ := Expansion.step1 y
  obtain ⟨v, a0, av⟩ := first ha hx
  obtain ⟨w, b0, bw⟩ := first hb hy
  obtain ⟨u, ⟨u₁, hu⟩, rfl⟩ := step2 ha a0 av
  obtain ⟨t, ⟨t₁, ht⟩, rfl⟩ := step2 hb b0 bw
  have ut : Unit (u * t) := ⟨u₁ * t₁, by rw [mul_mul_mul_comm, hu, ht, one_mul]⟩
  intro e
  refine (zeros (w := v + w) ut (x := 0) (by rw [← e]; ring)).2 ?_
  exact rem_eq (by simp) le_rfl (pos_pow _)

/-- Certifies `nt.digits.units.proof`: parts (a), (b) and (c) of `nt.digits.units`. In (b) the
number `v` is the number of zeros at the right end of `x`. -/
theorem units (p : ℕ) [Fact p.Prime] :
    (∀ (x : Adic p) (a : ℕ → ℤ), IsExpansion x a → ((∃ z, x * z = 1) ↔ a 0 ≠ 0)) ∧
    (∀ (x : Adic p) (a : ℕ → ℤ), IsExpansion x a → x ≠ 0 →
      ∃ (v : ℕ) (u : Adic p), (Unit u ∧ x = (p : Adic p) ^ v * u) ∧
        ((∀ i < v, a i = 0) ∧ a v ≠ 0) ∧
        ∀ (w : ℕ) (u' : Adic p), Unit u' → x = (p : Adic p) ^ w * u' → w = v ∧ u' = u) ∧
    (∀ x y : Adic p, x * y = 0 → x = 0 ∨ y = 0) := by
  refine ⟨fun x a h => step1 h, fun x a h hx => ?_, fun x y h => ?_⟩
  · obtain ⟨v, h0, hv⟩ := first h hx
    obtain ⟨u, hu, e⟩ := step2 h h0 hv
    exact ⟨v, u, ⟨hu, e⟩, ⟨h0, hv⟩, fun w u' => step3 h h0 hv e⟩
  · by_contra! c
    exact step4 c.1 c.2 h

/-- The remark after the statement: for `p ∤ b` there is exactly one `p`-adic integer `a / b`. -/
theorem fractions (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) : ∃! z : Adic p, b * z = a := by
  obtain ⟨d, hd, -⟩ := Expansion.step1 (b : Adic p)
  obtain ⟨z, hz⟩ := (step1 hd).mpr (by
    rw [← rem_one hd, (calculation 0 0 b 1).2.2, pow_one]
    exact fun e => hb (Int.dvd_of_emod_eq_zero e))
  refine ⟨z * a, by simp only; rw [← mul_assoc, hz, one_mul], fun y hy => ?_⟩
  rw [← hy, ← mul_assoc, mul_comm z, hz, one_mul]

end Arche.Lessons.First.W8Digits.Units
