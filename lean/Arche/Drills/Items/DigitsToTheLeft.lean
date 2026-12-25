import Arche.Lessons.First.W8Digits.Units
import Arche.Lessons.First.W8Digits.Ten
import Arche.Lessons.First.W8Digits.Seven
import Arche.Lessons.Padic.Squares

/-! Certificates for the fixed drills of `dev.nt.digits.expansion.digits-to-the-left`.

The model: `Adic g` is the ring of the `g`-adic integers of the page, for every base `g ≥ 2`, that is,
the systems of remainders modulo the powers of `g`. `rem x n` is the remainder of `x` modulo `g ^ n`,
an integer from `0` to `g ^ n - 1`; `rem x 1` is the last digit. `IsExpansion x a` says that
`… a 2, a 1, a 0` are the digits of `x`. Mathlib's `ℤ_[5]` is used once, inside the proof that `-1` has
a square root. The drill `closest-number` is about ordinary integers. -/

set_option autoImplicit false

namespace Arche.Drills.Items.DigitsToTheLeft

open Arche.Lessons.First.W8Digits.System Arche.Lessons.First.W8Digits.Expansion Finset
open Arche.Lessons.First.W8Digits.Units (Unit)
open Arche.Lessons.First.W8Digits

instance : Fact (Nat.Prime 3) := ⟨by decide⟩
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The last digits of `x` are those of the list, which is written as on paper: the last entry is the
last digit. Farther to the left anything may stand. -/
def Ends {g : ℕ} (x : Adic g) (ds : List ℤ) : Prop :=
  ∃ a, IsExpansion x a ∧ ∀ i < ds.length, a i = ds.reverse.getD i 0

/-- Exactly `v` zeros stand at the right end of `x`. -/
def Zeros {g : ℕ} (x : Adic g) (v : ℕ) : Prop :=
  ∃ a, IsExpansion x a ∧ (∀ i < v, a i = 0) ∧ a v ≠ 0

section general

variable {g : ℕ} [g.AtLeastTwo]

theorem rem_add' (x y : Adic g) (n : ℕ) : rem (x + y) n = (rem x n + rem y n) % (g : ℤ) ^ n :=
  (calculation x y 0 n).1

theorem rem_mul' (x y : Adic g) (n : ℕ) : rem (x * y) n = (rem x n * rem y n) % (g : ℤ) ^ n :=
  (calculation x y 0 n).2.1

theorem rem_int (c : ℤ) (n : ℕ) : rem (c : Adic g) n = c % (g : ℤ) ^ n := (calculation 0 0 c n).2.2

omit [g.AtLeastTwo] in
/-- The first remainders from the last digits. -/
theorem rem_digits {x : Adic g} {a : ℕ → ℤ} (h : IsExpansion x a) :
    rem x 1 = a 0 ∧ rem x 2 = a 0 + a 1 * g ∧ rem x 3 = a 0 + a 1 * g + a 2 * g ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [h.2] <;> simp [sum_range_succ]

/-- An integer with an inverse modulo every `g ^ n` has an inverse. -/
theorem inverse_iff (b : ℤ) : (∃ x : Adic g, (b : Adic g) * x = 1) ↔ IsCoprime b g := by
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg (cls 1) hx
    rw [map_mul, map_intCast, map_one, ← cast_rem, ← Int.cast_mul, ← Int.cast_one, cast_eq_iff,
      pow_one] at h
    obtain ⟨k, hk⟩ := h.dvd
    exact ⟨rem x 1, k, by linear_combination -hk⟩
  · intro h
    have cop : ∀ n : ℕ, ∃ s : ℤ, b * s ≡ 1 [ZMOD (g : ℤ) ^ n] := fun n => by
      obtain ⟨u, v, e⟩ := h.pow_right (n := n)
      exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -e⟩⟩
    choose s hs using cop
    refine ⟨mk s fun n => ?_, ext_cls fun n => ?_⟩
    · have h1 := (hs (n + 1)).of_dvd (pow_dvd_pow (g : ℤ) n.le_succ)
      calc s (n + 1) = 1 * s (n + 1) := by ring
        _ ≡ b * s n * s (n + 1) [ZMOD (g : ℤ) ^ n] := (hs n).symm.mul_right _
        _ = b * s (n + 1) * s n := by ring
        _ ≡ 1 * s n [ZMOD (g : ℤ) ^ n] := h1.mul_right _
        _ = s n := by ring
    · rw [map_mul, map_intCast, cls_mk, map_one, ← Int.cast_mul, ← Int.cast_one]
      exact cast_eq_iff.mpr (hs n)

omit [g.AtLeastTwo] in
/-- Two inverses of the same number are equal. -/
theorem inverse_unique {b x y : Adic g} (hx : b * x = 1) (hy : b * y = 1) : x = y := by
  linear_combination (-x) * hy + y * hx

end general

/-- `digits-to-the-left/last-three-digits`, in the `10`-adic integers. Exactly one `x` satisfies
`3x = 1` and exactly one `7x = 1`; their remainders modulo `1000` are `667` and `143`, and that of
`-137` is `863`. The digits of `-137` are `3, 6, 8` from the right and then only nines. -/
theorem last_three_digits :
    ((∃! x : Adic 10, 3 * x = 1) ∧ ∀ x : Adic 10, 3 * x = 1 → rem x 3 = 667) ∧
    ((∃! x : Adic 10, 7 * x = 1) ∧ ∀ x : Adic 10, 7 * x = 1 → rem x 3 = 143) ∧
    rem (-137 : Adic 10) 3 = 863 ∧
    -- the explanation
    ((3 : ℤ) * 667 = 2001 ∧ (7 : ℤ) * 143 = 1001) ∧
    (∀ a, IsExpansion (-137 : Adic 10) a → a 0 = 3 ∧ a 1 = 6 ∧ a 2 = 8 ∧ ∀ k ≥ 3, a k = 9) := by
  have one : rem (1 : Adic 10) 3 = 1 := by simpa using rem_int (g := 10) 1 3
  have m : ((-137 : ℤ) : Adic 10) = -137 := by push_cast; rfl
  have r : ∀ n ≥ 3, rem (-137 : Adic 10) n = 10 ^ n - 137 := fun n hn => by
    have big : (10 : ℤ) ^ 3 ≤ 10 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [← m, rem_int]
    push_cast
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by linarith) (by linarith)]
    ring
  have ex : ∀ b : ℤ, IsCoprime b (10 : ℕ) → ∃! x : Adic 10, (b : Adic 10) * x = 1 := fun b h => by
    obtain ⟨x, hx⟩ := (inverse_iff (g := 10) b).mpr h
    exact ⟨x, hx, fun y hy => inverse_unique hy hx⟩
  have c3 : ((3 : ℤ) : Adic 10) = 3 := by push_cast; rfl
  have c7 : ((7 : ℤ) : Adic 10) = 7 := by push_cast; rfl
  refine ⟨⟨c3 ▸ ex 3 (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)), fun x hx => ?_⟩,
    ⟨c7 ▸ ex 7 (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)), fun x hx => ?_⟩,
    by rw [r 3 le_rfl]; norm_num, by norm_num, fun a ha => ?_⟩
  · have h := rem_mul' (3 : Adic 10) x 3
    rw [hx, one, ← c3, rem_int] at h
    have h0 := rem_nonneg x 3
    have h1 := rem_lt x 3
    norm_num at h h1
    omega
  · have h := rem_mul' (7 : Adic 10) x 3
    rw [hx, one, ← c7, rem_int] at h
    have h0 := rem_nonneg x 3
    have h1 := rem_lt x 3
    norm_num at h h1
    omega
  · have d := (rem_digits ha).2.2
    rw [r 3 le_rfl] at d
    have b0 := ha.1 0
    have b1 := ha.1 1
    have b2 := ha.1 2
    norm_num at d b0 b1 b2
    refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
    have s := ha.succ k
    rw [r k hk, r (k + 1) (by omega)] at s
    refine mul_right_cancel₀ (pow_ne_zero k (by norm_num : (10 : ℤ) ≠ 0)) ?_
    push_cast at s
    rw [← s]
    ring

/-- `digits-to-the-left/which-have-inverse`, in the `10`-adic integers. An integer `b` has a number `x`
with `b x = 1` exactly if `b` is coprime to `10`, that is, neither even nor divisible by `5`. So `21`,
`49` and `-1` have one, `15` and `6` have none. -/
theorem which_have_inverse :
    ((∃ x : Adic 10, 21 * x = 1) ∧ (¬ ∃ x : Adic 10, 15 * x = 1) ∧ (∃ x : Adic 10, 49 * x = 1) ∧
      (∃ x : Adic 10, -1 * x = 1) ∧ ¬ ∃ x : Adic 10, 6 * x = 1) ∧
    -- the general rule
    (∀ b : ℤ, (∃ x : Adic 10, (b : Adic 10) * x = 1) ↔ IsCoprime b 10) ∧
    (∀ b : ℤ, IsCoprime b 10 ↔ ¬ 2 ∣ b ∧ ¬ 5 ∣ b) ∧
    -- exactly one inverse modulo each power
    (∀ b : ℤ, IsCoprime b 10 → ∀ n : ℕ, ∃! s : ℤ, (0 ≤ s ∧ s < 10 ^ n) ∧ b * s ≡ 1 [ZMOD 10 ^ n]) ∧
    -- the last digit of a product, and the notes
    (∀ x y : Adic 10, rem (x * y) 1 = rem x 1 * rem y 1 % 10) ∧
    (∀ x : Adic 10, rem (15 * x) 1 = 0 ∨ rem (15 * x) 1 = 5) ∧
    (∀ x : Adic 10, -1 * x = 1 ↔ x = -1) ∧
    (∀ x : Adic 10, 2 ∣ rem (6 * x) 1) := by
  have rule : ∀ b : ℤ, (∃ x : Adic 10, (b : Adic 10) * x = 1) ↔ IsCoprime b 10 :=
    fun b => by exact_mod_cast inverse_iff (g := 10) b
  have cop : ∀ b : ℤ, IsCoprime b 10 ↔ ¬ 2 ∣ b ∧ ¬ 5 ∣ b := fun b => by
    rw [show (10 : ℤ) = 2 * 5 by norm_num, IsCoprime.mul_right_iff, isCoprime_comm,
      isCoprime_comm (x := b) (y := 5), Int.prime_two.coprime_iff_not_dvd,
      (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)).coprime_iff_not_dvd]
  have c : ∀ b : ℤ, (∃ x : Adic 10, (b : Adic 10) * x = 1) ↔ ¬ 2 ∣ b ∧ ¬ 5 ∣ b :=
    fun b => (rule b).trans (cop b)
  have last : ∀ x y : Adic 10, rem (x * y) 1 = rem x 1 * rem y 1 % 10 := fun x y => by
    simpa using rem_mul' x y 1
  have i21 := (c 21).mpr (by omega)
  have i15 := mt (c 15).mp (by omega)
  have i49 := (c 49).mpr (by omega)
  have i6 := mt (c 6).mp (by omega)
  push_cast at i21 i15 i49 i6
  refine ⟨⟨i21, i15, i49, ⟨-1, by ring⟩, i6⟩, rule, cop, fun b hb n => ?_, last, fun x => ?_,
    fun x => ⟨fun h => by linear_combination -h, fun h => by rw [h]; ring⟩, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := (rule b).mpr hb
    have e : b * rem x n ≡ 1 [ZMOD 10 ^ n] := by
      have h := congrArg (cls n) hx
      rw [map_mul, map_intCast, map_one, ← cast_rem, ← Int.cast_mul, ← Int.cast_one,
        cast_eq_iff] at h
      exact_mod_cast h
    have l := rem_lt x n
    push_cast at l
    refine ⟨rem x n, ⟨⟨rem_nonneg x n, l⟩, e⟩, fun s ⟨hs, h⟩ => ?_⟩
    have : s ≡ rem x n [ZMOD 10 ^ n] := by
      calc s = 1 * s := by ring
        _ ≡ b * rem x n * s [ZMOD 10 ^ n] := e.symm.mul_right _
        _ = b * s * rem x n := by ring
        _ ≡ 1 * rem x n [ZMOD 10 ^ n] := h.mul_right _
        _ = rem x n := by ring
    rwa [Int.ModEq, Int.emod_eq_of_lt hs.1 hs.2, Int.emod_eq_of_lt (rem_nonneg x n) l] at this
  · have h15 : rem (15 : Adic 10) 1 = 5 := by simpa using rem_int (g := 10) 15 1
    rw [last, h15]
    omega
  · have h6 : rem (6 : Adic 10) 1 = 6 := by simpa using rem_int (g := 10) 6 1
    rw [last, h6]
    omega

/-- In a prime base only `0` and `1` are their own squares. -/
theorem prime_square {p : ℕ} [Fact p.Prime] {x : Adic p} (h : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have := (Units.units p).2.2 x (x - 1) (by linear_combination h)
  exact this.imp_right sub_eq_zero.mp

/-- `digits-to-the-left/own-square`, in the `10`-adic integers. Exactly one `e` with the last digits
`90625` satisfies `e ^ 2 = e`. For it `e (1 - e) = 0`, though `e` is neither `0` nor `1`. It has no
inverse, and it may not be cancelled: `e * 1 = e * e`. The last conjunct corrects the last note: the
number `2` has no inverse either, and still it may be cancelled. -/
theorem own_square :
    (∃! e : Adic 10, e ^ 2 = e ∧ rem e 5 = 90625) ∧
    (∀ e : Adic 10, e ^ 2 = e → rem e 5 = 90625 →
      (e * (1 - e) = 0 ∧ e ≠ 0 ∧ e ≠ 1) ∧
      (¬ ∃ z : Adic 10, e * z = 1) ∧
      (¬ ∀ x y : Adic 10, e * x = e * y → x = y) ∧
      -- the notes and the explanation
      (∀ x : Adic 10, rem (e * x) 1 ≠ 1) ∧ rem e 1 = 5 ∧ rem (1 - e) 1 = 6 ∧
      e * 1 = e * e ∧ 1 ≠ e) ∧
    (∀ e : Adic 10, e ^ 2 = e → (∃ z, e * z = 1) → e = 1) ∧
    ((¬ ∃ z : Adic 10, 2 * z = 1) ∧ ∀ x y : Adic 10, 2 * x = 2 * y → x = y) := by
  have last : ∀ {e : Adic 10}, rem e 5 = 90625 → rem e 1 = 5 := fun {e} h => by
    have := rem_of_le e (show 1 ≤ 5 by norm_num)
    have h0 := rem_nonneg e 1
    have h1 := rem_lt e 1
    rw [h] at this
    simp only [Int.ModEq] at this
    norm_num at this h1
    omega
  have small : ∀ c : ℤ, rem (c : Adic 10) 1 = c % 10 := fun c => by simpa using rem_int (g := 10) c 1
  have r0 : rem (0 : Adic 10) 1 = 0 := by simpa using small 0
  have r1 : rem (1 : Adic 10) 1 = 1 := by simpa using small 1
  have r2 : rem (2 : Adic 10) 1 = 2 := by simpa using small 2
  have mul : ∀ x y : Adic 10, rem (x * y) 1 = rem x 1 * rem y 1 % 10 := fun x y => by
    simpa using rem_mul' x y 1
  -- the pair of a number that is its own square and ends in `5`
  have pr : ∀ e : Adic 10, e ^ 2 = e → rem e 1 = 5 → Ten.pair e = (1, 0) := fun e he h5 => by
    have e2 : (Ten.pair e).1 ^ 2 = (Ten.pair e).1 := by
      rw [← Prod.pow_fst, ← map_pow, he]
    have e5 : (Ten.pair e).2 ^ 2 = (Ten.pair e).2 := by
      rw [← Prod.pow_snd, ← map_pow, he]
    have k2 : cls 1 (Ten.pair e).1 = ((5 : ℤ) : ZMod (2 ^ 1)) := by
      rw [← h5]; exact Ten.cls_down (by norm_num : 2 ∣ 10) e 1
    have k5 : cls 1 (Ten.pair e).2 = ((5 : ℤ) : ZMod (5 ^ 1)) := by
      rw [← h5]; exact Ten.cls_down (by norm_num : 5 ∣ 10) e 1
    refine Prod.ext ((prime_square e2).resolve_left fun h => ?_)
      ((prime_square e5).resolve_right fun h => ?_)
    · rw [h, map_zero] at k2
      exact absurd k2 (by decide)
    · rw [h, map_one] at k5
      exact absurd k5 (by decide)
  have inv : ∀ e : Adic 10, e ^ 2 = e → (∃ z, e * z = 1) → e = 1 := fun e he ⟨z, hz⟩ => by
    linear_combination z * he - (e - 1) * hz
  refine ⟨?_, fun e he h5 => ?_, inv, ⟨?_, fun x y h => ?_⟩⟩
  · obtain ⟨-, e, -, f, h0, -⟩ := Ten.witness
    have he : e ^ 2 = e := by linear_combination h0
    exact ⟨e, ⟨he, f.2.2.2.2.1⟩, fun y hy =>
      Ten.pair_bijective.1 ((pr y hy.1 (last hy.2)).trans (pr e he f.1).symm)⟩
  · have l := last h5
    have n0 : e ≠ 0 := fun h => by rw [h, r0] at l; norm_num at l
    have n1 : e ≠ 1 := fun h => by rw [h, r1] at l; norm_num at l
    have six : rem (1 - e) 1 = 6 := by
      have h := rem_add' (1 - e) e 1
      rw [sub_add_cancel, r1, l] at h
      have h0 := rem_nonneg (1 - e) 1
      have h1 := rem_lt (1 - e) 1
      norm_num at h h1
      omega
    have ee : e * 1 = e * e := by linear_combination -he
    exact ⟨⟨by linear_combination -he, n0, n1⟩, fun h => n1 (inv e he h),
      fun H => n1 (H 1 e ee).symm, fun x h => by rw [mul, l] at h; omega, l, six, ee, n1.symm⟩
  · rintro ⟨z, hz⟩
    have := mul 2 z
    rw [hz, r1, r2] at this
    omega
  · refine ext_cls fun n => ?_
    have h' := congrArg (cls (n + 1)) h
    have t : ∀ w : Adic 10, cls (n + 1) (2 * w) = ((2 * rem w (n + 1) : ℤ) : ZMod (10 ^ (n + 1))) :=
      fun w => by push_cast; rw [cast_rem, map_mul, map_ofNat]
    rw [t, t, cast_eq_iff] at h'
    have d := h'.dvd
    push_cast at d
    rw [← mul_sub, pow_succ, show (10 : ℤ) ^ n * 10 = 2 * (10 ^ n * 5) by ring] at d
    have d' := (dvd_mul_right _ _).trans (Int.dvd_of_mul_dvd_mul_left (by norm_num) d)
    have m : rem x (n + 1) ≡ rem y (n + 1) [ZMOD ((10 : ℕ) : ℤ) ^ n] :=
      Int.modEq_iff_dvd.mpr (by exact_mod_cast d')
    rw [← cast_rem, ← cast_rem]
    exact cast_eq_iff.mpr (((rem_succ x n).symm.trans m).trans (rem_succ y n))

/-- The base `4` gives the same numbers as the base `2`: the remainders modulo `2 ^ n` that belong to
a `4`-adic integer form a `2`-adic integer, and this is a bijection that respects sums and products. -/
theorem four_two : Function.Bijective (Ten.down (by norm_num : 2 ∣ 4) : Adic 4 →+* Adic 2) := by
  have sq : ∀ n : ℕ, ((4 : ℕ) : ℤ) ^ n = ((2 : ℕ) : ℤ) ^ (2 * n) := fun n => by
    rw [pow_mul]; norm_num
  constructor
  · intro x y h
    refine ext_cls fun n => ?_
    have h' := congrArg (cls (2 * n)) h
    rw [Ten.cls_down, Ten.cls_down, cast_eq_iff, ← sq] at h'
    rw [← cast_rem, ← cast_rem]
    exact cast_eq_iff.mpr (((rem_of_le x (by omega)).symm.trans h').trans (rem_of_le y (by omega)))
  · intro z
    refine ⟨mk (fun n => rem z (2 * n)) fun n => ?_, ext_cls fun n => ?_⟩
    · rw [sq]
      exact rem_of_le z (by omega)
    · rw [Ten.cls_down, ← cast_rem z n]
      refine cast_eq_iff.mpr (Int.ModEq.trans ?_ (rem_of_le z (show n ≤ 2 * n by omega)))
      have e := cast_eq_iff.mp ((cast_rem _ n).trans (cls_mk (g := 4) (fun n => rem z (2 * n))
        (fun n => by rw [sq]; exact rem_of_le z (by omega)) n))
      exact e.of_dvd (pow_dvd_pow_of_dvd (by norm_num) n)

/-- `digits-to-the-left/base-four`, in the `4`-adic integers: a product of two numbers other than `0`
is not `0`. The steps of the explanation: every `x ≠ 0` is `2 ^ a * s` where the last digit of `s` is
odd; a product of two numbers with odd last digits has an odd last digit; so `2 ^ a s * 2 ^ b t` is not
divisible by `2 ^ (a + b + 1)`; and the `4`-adic integers are the same ring as the `2`-adic ones. -/
theorem base_four :
    (¬ ∃ x y : Adic 4, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) ∧
    (∀ x : Adic 4, x ≠ 0 → ∃ (a : ℕ) (s : Adic 4), x = 2 ^ a * s ∧ Odd (rem s 1)) ∧
    (∀ s t : Adic 4, Odd (rem s 1) → Odd (rem t 1) → Odd (rem (s * t) 1) ∧
      ∀ a b : ℕ, ¬ 2 ^ (a + b + 1) ∣ (2 ^ a * s) * (2 ^ b * t)) ∧
    Nonempty (Adic 4 ≃+* Adic 2) := by
  let f : Adic 4 →+* Adic 2 := Ten.down (by norm_num : 2 ∣ 4)
  have hf : Function.Bijective f := four_two
  have noz : ∀ x y : Adic 4, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := fun x y hx hy h =>
    Units.step4 (p := 2) ((map_ne_zero_iff f hf.1).mpr hx) ((map_ne_zero_iff f hf.1).mpr hy)
      (by rw [← map_mul, h, map_zero])
  have mul : ∀ x y : Adic 4, rem (x * y) 1 = rem x 1 * rem y 1 % 4 := fun x y => by
    simpa using rem_mul' x y 1
  have r2 : rem (2 : Adic 4) 1 = 2 := by simpa using rem_int (g := 4) 2 1
  have r0 : rem (0 : Adic 4) 1 = 0 := by simpa using rem_int (g := 4) 0 1
  have two : (2 : Adic 4) ≠ 0 := fun h => by rw [h, r0] at r2; norm_num at r2
  have pow : ∀ n : ℕ, (2 : Adic 4) ^ n ≠ 0 := fun n => by
    induction n with
    | zero =>
      rw [pow_zero]
      intro h
      exact two (by linear_combination 2 * h)
    | succ n ih => rw [pow_succ]; exact noz _ _ ih two
  refine ⟨fun ⟨x, y, hx, hy, h⟩ => noz x y hx hy h, fun x hx => ?_, fun s t hs ht => ?_,
    ⟨RingEquiv.ofBijective f hf⟩⟩
  · obtain ⟨a, ha, -⟩ := Expansion.step1 (f x)
    obtain ⟨v, u, ⟨hu, e⟩, -⟩ := (Units.units 2).2.1 (f x) a ha ((map_ne_zero_iff f hf.1).mpr hx)
    obtain ⟨s, rfl⟩ := hf.2 u
    refine ⟨v, s, hf.1 ?_, ?_⟩
    · rw [e, map_mul, map_pow, map_ofNat]; rfl
    · obtain ⟨z, hz⟩ := hu
      by_contra ho
      rw [Int.not_odd_iff_even] at ho
      have k : cls 1 (f s) = 0 := by
        rw [show cls 1 (f s) = _ from Ten.cls_down (by norm_num : 2 ∣ 4) s 1, ← Int.cast_zero,
          cast_eq_iff]
        exact Int.modEq_zero_iff_dvd.mpr (by simpa using ho.two_dvd)
      have k' := congrArg (cls 1) hz
      rw [map_mul, k, zero_mul, map_one] at k'
      exact absurd k' (by decide)
  · have o : Odd (rem (s * t) 1) := by
      have := hs.mul ht
      rw [mul, Int.odd_iff]
      rw [Int.odd_iff] at this
      omega
    refine ⟨o, fun a b ⟨c, h⟩ => ?_⟩
    have h' : (2 : Adic 4) ^ (a + b) * (s * t - 2 * c) = 0 := by
      rw [pow_succ, pow_add] at h
      rw [pow_add]
      linear_combination h
    have st : s * t = 2 * c := by
      by_contra n
      exact noz _ _ (pow (a + b)) (sub_ne_zero.mpr n) h'
    rw [st, mul, r2, Int.odd_iff] at o
    omega

/-- Numbers with prescribed last digits exist, so a statement about all of them is not empty. -/
theorem exists_ends (g : ℕ) [g.AtLeastTwo] {ds : List ℤ} (h : ∀ d ∈ ds, 0 ≤ d ∧ d < g) :
    ∃ x : Adic g, Ends x ds := by
  have hd : Digits g fun i => ds.reverse.getD i 0 := fun i => by
    rcases lt_or_ge i ds.reverse.length with l | l
    · simp only [List.getD_eq_getElem _ _ l]
      exact h _ (List.mem_reverse.mp (List.getElem_mem l))
    · simp only [List.getD_eq_default _ _ l]
      have := two_le (g := g)
      omega
  obtain ⟨x, hx, -⟩ := Expansion.step2 hd
  exact ⟨x, _, hx, fun _ _ => rfl⟩

/-- `digits-to-the-left/which-units`, in the `5`-adic integers. Every number that ends in `1313132`
has an inverse, and no number that ends in `4440`; such numbers exist. `-1` is its own inverse. There is
exactly one number `3/4`, and it has the inverse `4/3`. The integer ten ends in `20` and has none. -/
theorem which_units :
    ((∃ x : Adic 5, Ends x [1, 3, 1, 3, 1, 3, 2]) ∧
      ∀ x : Adic 5, Ends x [1, 3, 1, 3, 1, 3, 2] → Unit x) ∧
    ((∃ x : Adic 5, Ends x [4, 4, 4, 0]) ∧ ∀ x : Adic 5, Ends x [4, 4, 4, 0] → ¬ Unit x) ∧
    Unit (-1 : Adic 5) ∧
    ((∃! q : Adic 5, 4 * q = 3) ∧ ∀ q : Adic 5, 4 * q = 3 → Unit q) ∧
    ¬ Unit (10 : Adic 5) ∧
    -- the explanation: the rule for every prime base, and the details
    (∀ (p : ℕ) [Fact p.Prime] (x : Adic p) (a : ℕ → ℤ), IsExpansion x a → (Unit x ↔ a 0 ≠ 0)) ∧
    ((-1 : Adic 5) * -1 = 1 ∧ IsExpansion (-1 : Adic 5) fun _ => 4) ∧
    (∀ q z w : Adic 5, 4 * q = 3 → 4 * z = 1 → 3 * w = 4 → q = 3 * z ∧ q * w = 1) ∧
    ((∃ z : Adic 5, 4 * z = 1) ∧ ∃ w : Adic 5, 3 * w = 4) ∧
    Ends (10 : Adic 5) [2, 0] := by
  have rule : ∀ (p : ℕ) [Fact p.Prime] (x : Adic p) (a : ℕ → ℤ), IsExpansion x a →
      (Unit x ↔ a 0 ≠ 0) := fun p _ x a h => Units.step1 h
  obtain ⟨z, hz, uz⟩ := Units.fractions (p := 5) 1 4 (by norm_num)
  obtain ⟨w, hw, -⟩ := Units.fractions (p := 5) 4 3 (by norm_num)
  have fr := Units.fractions (p := 5) 3 4 (by norm_num)
  push_cast at hz hw fr
  have rel : ∀ q z w : Adic 5, 4 * q = 3 → 4 * z = 1 → 3 * w = 4 → q = 3 * z ∧ q * w = 1 :=
    fun q z w hq hz hw => ⟨by linear_combination (-q) * hz + z * hq,
      by linear_combination (-q * w) * hz + z * w * hq + z * hw + hz⟩
  have ten : Ends (10 : Adic 5) [2, 0] := by
    obtain ⟨a, ha, -⟩ := Expansion.step1 (10 : Adic 5)
    have d := (rem_digits ha).2.1
    have c : rem (10 : Adic 5) 2 = 10 := by simpa using rem_int (g := 5) 10 2
    have b0 := ha.1 0
    have b1 := ha.1 1
    rw [c] at d
    push_cast at d b0 b1
    refine ⟨a, ha, fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · change a 0 = 0; omega
    · change a 1 = 2; omega
  have minus : IsExpansion (-1 : Adic 5) fun _ => 4 := by
    refine ⟨fun _ => by norm_num, fun n => ?_⟩
    have s : ∑ i ∈ range n, (4 : ℤ) * ((5 : ℕ) : ℤ) ^ i = ((5 : ℕ) : ℤ) ^ n - 1 := by
      rw [← mul_sum, ← geom_sum_mul]
      push_cast
      ring
    have p := pos_pow (g := 5) n
    rw [s]
    refine rem_eq ?_ (by omega) (by omega)
    rw [map_neg, map_one, show (-1 : ZMod (5 ^ n)) = ((-1 : ℤ) : ZMod (5 ^ n)) by simp]
    exact cast_eq_iff.mpr (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
  refine ⟨⟨exists_ends 5 (by decide), fun x ⟨a, ha, h⟩ => ?_⟩,
    ⟨exists_ends 5 (by decide), fun x ⟨a, ha, h⟩ => ?_⟩, ⟨-1, by ring⟩,
    ⟨fr, fun q hq => ⟨w, (rel q z w hq hz hw).2⟩⟩, ?_, rule, ⟨by ring, minus⟩, rel,
    ⟨⟨z, hz⟩, ⟨w, hw⟩⟩, ten⟩
  · rw [rule 5 x a ha, h 0 (by decide)]
    decide
  · rw [rule 5 x a ha, h 0 (by decide)]
    decide
  · obtain ⟨a, ha, h⟩ := ten
    rw [rule 5 _ a ha, h 0 (by decide)]
    decide

/-- `digits-to-the-left/zeros-and-unit`, in the `3`-adic integers. Let `x` be any number that ends in
`12100`. Then `x = 3 ^ v * u` with a last digit of `u` other than `0` is possible, and in every such way
of writing `v = 2`, `u` has the remainder `7` modulo `9`, there is exactly one `z` with `u z = 1`, and
it has the remainder `4`. -/
theorem zeros_and_unit :
    (∃ x : Adic 3, Ends x [1, 2, 1, 0, 0]) ∧
    ∀ x : Adic 3, Ends x [1, 2, 1, 0, 0] →
      (∃ (v : ℕ) (u : Adic 3), x = 3 ^ v * u ∧ rem u 1 ≠ 0) ∧
      ∀ (v : ℕ) (u : Adic 3), x = 3 ^ v * u → rem u 1 ≠ 0 →
        v = 2 ∧ rem u 2 = 7 ∧ (∃! z, u * z = 1) ∧ (∀ z, u * z = 1 → rem z 2 = 4) ∧
        -- the explanation: `u` ends in `121`, and `z` in `11`
        Ends u [1, 2, 1] ∧ (∀ z, u * z = 1 → Ends z [1, 1]) := by
  have c3 : ((3 : ℕ) : Adic 3) = 3 := by norm_num
  have unit : ∀ u : Adic 3, Unit u ↔ rem u 1 ≠ 0 := fun u => by
    obtain ⟨a, ha, -⟩ := Expansion.step1 u
    rw [Units.step1 ha, Units.rem_one ha]
  refine ⟨exists_ends 3 (by decide), fun x ⟨a, ha, h⟩ => ?_⟩
  have a0 : a 0 = 0 := h 0 (by decide)
  have a1 : a 1 = 0 := h 1 (by decide)
  have a2 : a 2 = 1 := h 2 (by decide)
  have a3 : a 3 = 2 := h 3 (by decide)
  have a4 : a 4 = 1 := h 4 (by decide)
  have z2 : ∀ i < 2, a i = 0 := fun i hi => by interval_cases i <;> assumption
  have x5 : rem x 5 = 144 := by
    rw [ha.2]
    simp [sum_range_succ, a0, a1, a2, a3, a4]
  refine ⟨?_, fun v u hx hu => ?_⟩
  · obtain ⟨u, hu, e⟩ := Units.step2 ha z2 (by rw [a2]; norm_num)
    exact ⟨2, u, by rw [e, c3], (unit u).mp hu⟩
  · have uu := (unit u).mpr hu
    have hv : v = 2 := by
      obtain ⟨h0', hw⟩ := Units.zeros_digits ha (Units.zeros uu (by rw [hx, c3]))
      rcases lt_trichotomy v 2 with l | l | l
      · exact absurd (z2 v l) hw
      · exact l
      · exact absurd (h0' 2 l) (by rw [a2]; norm_num)
    subst hv
    have e := rem_mul' (3 ^ 2) u 5
    have n9 : rem (3 ^ 2 : Adic 3) 5 = 9 := by
      have := rem_int (g := 3) 9 5
      push_cast at this
      rw [show (3 : Adic 3) ^ 2 = 9 by norm_num, this]
    rw [← hx, x5, n9] at e
    have m3 := rem_of_le u (show 3 ≤ 5 by norm_num)
    have m2 := rem_of_le u (show 2 ≤ 5 by norm_num)
    have b3 := rem_nonneg u 3
    have l3 := rem_lt u 3
    have b2 := rem_nonneg u 2
    have l2 := rem_lt u 2
    simp only [Int.ModEq] at m3 m2
    norm_num at e m3 m2 l3 l2
    have u2 : rem u 2 = 7 := by omega
    have u3 : rem u 3 = 16 := by omega
    have r1 : rem (1 : Adic 3) 2 = 1 := by simpa using rem_int (g := 3) 1 2
    have z4 : ∀ z, u * z = 1 → rem z 2 = 4 := fun z hz => by
      have e := rem_mul' u z 2
      rw [hz, r1, u2] at e
      have b := rem_nonneg z 2
      have l := rem_lt z 2
      norm_num at e l
      omega
    obtain ⟨z, hz⟩ := uu
    refine ⟨rfl, u2, ⟨z, hz, fun y hy => inverse_unique hy hz⟩, z4, ?_, fun z hz => ?_⟩
    · obtain ⟨b, hb, -⟩ := Expansion.step1 u
      have d := (rem_digits hb).2.2
      have c0 := hb.1 0
      have c1 := hb.1 1
      have c2 := hb.1 2
      rw [u3] at d
      norm_num at d c0 c1 c2
      refine ⟨b, hb, fun i hi => ?_⟩
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · change b 0 = 1; omega
      · change b 1 = 2; omega
      · change b 2 = 1; omega
    · obtain ⟨b, hb, -⟩ := Expansion.step1 z
      have d := (rem_digits hb).2.1
      have c0 := hb.1 0
      have c1 := hb.1 1
      rw [z4 z hz] at d
      norm_num at d c0 c1
      refine ⟨b, hb, fun i hi => ?_⟩
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · change b 0 = 1; omega
      · change b 1 = 1; omega

/-- `r` is the distance of the integers `a` and `b` in the drill: `1 / 5 ^ v`, where `5 ^ v` is the
highest power of `5` that divides `a - b`. -/
def IsDist (a b : ℤ) (r : ℚ) : Prop :=
  ∃ v : ℕ, (5 ^ v ∣ a - b ∧ ∀ w : ℕ, 5 ^ w ∣ a - b → w ≤ v) ∧ r = 1 / 5 ^ v

/-- `digits-to-the-left/closest-number`, for ordinary integers. Two different integers have exactly one
distance. The distances of `8`, `2`, `32`, `132` from `7` are `1`, `1/5`, `1/25`, `1/125`, so `132` is
closer than each of the others. In base five `7` and `132` are `12` and `1012`; they agree in the last
three digits, and not in the last four. -/
theorem closest_number :
    (∀ a b : ℤ, a ≠ b → ∃! r, IsDist a b r) ∧
    (IsDist 7 8 1 ∧ IsDist 7 2 (1 / 5) ∧ IsDist 7 32 (1 / 25) ∧ IsDist 7 132 (1 / 125)) ∧
    (∀ b ∈ ({8, 2, 32} : Set ℤ), ∀ r s : ℚ, IsDist 7 132 r → IsDist 7 b s → r < s) ∧
    -- the explanation
    ((8 : ℤ) - 7 = 1 ∧ (7 : ℤ) - 2 = 5 ∧ (32 : ℤ) - 7 = 25 ∧ (132 : ℤ) - 7 = 125) ∧
    (Nat.digits 5 7 = [2, 1] ∧ Nat.digits 5 132 = [2, 1, 0, 1]) ∧
    (7 % 5 ^ 3 = 132 % 5 ^ 3 ∧ 7 % 5 ^ 4 ≠ 132 % 5 ^ 4) := by
  have uniq : ∀ {a b : ℤ} {r s : ℚ}, IsDist a b r → IsDist a b s → r = s := by
    rintro a b r s ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    rw [le_antisymm (hw.2 v hv.1) (hv.2 w hw.1)]
  have mk : ∀ {a b : ℤ} (v : ℕ), 5 ^ v ∣ a - b → ¬ 5 ^ (v + 1) ∣ a - b → IsDist a b (1 / 5 ^ v) :=
    fun {a b} v h n => ⟨v, ⟨h, fun w hw => by
      by_contra l
      exact n ((pow_dvd_pow 5 (by omega)).trans hw)⟩, rfl⟩
  have d8 : IsDist 7 8 1 := by simpa using mk (a := 7) (b := 8) 0 (by norm_num) (by norm_num)
  have d2 : IsDist 7 2 (1 / 5) := by simpa using mk (a := 7) (b := 2) 1 (by norm_num) (by norm_num)
  have d32 : IsDist 7 32 (1 / 25) := by
    have := mk (a := 7) (b := 32) 2 (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have d132 : IsDist 7 132 (1 / 125) := by
    have := mk (a := 7) (b := 132) 3 (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  refine ⟨fun a b h => ?_, ⟨d8, d2, d32, d132⟩, ?_, by norm_num, by norm_num, by norm_num⟩
  · have fin : FiniteMultiplicity (5 : ℤ) (a - b) :=
      Int.finiteMultiplicity_iff.mpr ⟨by decide, sub_ne_zero.mpr h⟩
    exact ⟨_, mk _ (pow_multiplicity_dvd 5 (a - b))
      (fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)), fun s hs =>
        uniq hs (mk _ (pow_multiplicity_dvd 5 (a - b))
          (fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)))⟩
  · rintro b (rfl | rfl | rfl) r s hr hs
    · rw [uniq hr d132, uniq hs d8]; norm_num
    · rw [uniq hr d132, uniq hs d2]; norm_num
    · rw [uniq hr d132, uniq hs d32]; norm_num

/-- `s` is the size of the `3`-adic integer `x`: `1 / 3 ^ v`, where exactly `v` zeros stand at the right
end of `x`. -/
def IsSize (x : Adic 3) (s : ℚ) : Prop := ∃ v : ℕ, Zeros x v ∧ s = 1 / 3 ^ v

/-- `digits-to-the-left/size-of-sum`, in the `3`-adic integers. Every `x ≠ 0` has exactly one size. If
`x` has the size `1/9` and `y` the size `1/3`, then `m = 3` is the only integer for which `x + y` has the
size `1/m`, and `n = 27` the only one for which `x y` has the size `1/n`. Such `x` and `y` exist. -/
theorem size_of_sum :
    (∀ x : Adic 3, x ≠ 0 → ∃! s, IsSize x s) ∧
    ((∃ x, IsSize x (1 / 9)) ∧ ∃ y, IsSize y (1 / 3)) ∧
    ∀ x y : Adic 3, IsSize x (1 / 9) → IsSize y (1 / 3) →
      (∀ m : ℤ, IsSize (x + y) (1 / m) ↔ m = 3) ∧
      (∀ n : ℤ, IsSize (x * y) (1 / n) ↔ n = 27) ∧
      -- the explanation: the zeros, and the second digit of the sum is that of `y`
      (Zeros x 2 ∧ Zeros y 1 ∧ Zeros (x + y) 1 ∧ Zeros (x * y) 3) ∧
      ∀ b c, IsExpansion y b → IsExpansion (x + y) c → c 1 = b 1 ∧ b 1 ≠ 0 := by
  have uz : ∀ {x : Adic 3} {v w : ℕ}, Zeros x v → Zeros x w → v = w := by
    rintro x v w ⟨a, ha, h0, hv⟩ ⟨b, hb, k0, hw⟩
    obtain rfl := (Expansion.step1 x).unique ha hb
    rcases lt_trichotomy v w with l | l | l
    · exact absurd (k0 v l) hv
    · exact l
    · exact absurd (h0 w l) hw
  have toZ : ∀ {x : Adic 3} {v : ℕ}, IsSize x (1 / 3 ^ v) → Zeros x v := by
    rintro x v ⟨w, hw, e⟩
    have : (3 : ℚ) ^ v = 3 ^ w := by simpa using e
    rwa [pow_right_injective₀ (by norm_num) (by norm_num) this]
  have ofR : ∀ {x : Adic 3} {v : ℕ}, (∀ i ≤ v, rem x i = 0) ∧ rem x (v + 1) ≠ 0 → Zeros x v :=
    fun {x v} h => by
      obtain ⟨a, ha, -⟩ := Expansion.step1 x
      exact ⟨a, ha, Units.zeros_digits ha h⟩
  have only : ∀ {x : Adic 3} {v : ℕ}, Zeros x v → ∀ m : ℤ, IsSize x (1 / m) ↔ m = 3 ^ v := by
    refine fun {x v} h m => ⟨fun ⟨w, hw, e⟩ => ?_, fun e => ⟨v, h, by rw [e]; push_cast; rfl⟩⟩
    rw [uz hw h] at e
    have e' : (m : ℚ) = 3 ^ v := by simpa using e
    exact_mod_cast e'
  have c3 : ((3 : ℕ) : Adic 3) = 3 := by norm_num
  have u1 : Unit (1 : Adic 3) := ⟨1, one_mul 1⟩
  refine ⟨fun x hx => ?_, ⟨⟨3 ^ 2, 2, ofR (Units.zeros u1 (by rw [c3, mul_one])), by norm_num⟩,
    ⟨3 ^ 1, 1, ofR (Units.zeros u1 (by rw [c3, mul_one])), by norm_num⟩⟩, fun x y hx hy => ?_⟩
  · obtain ⟨a, ha, -⟩ := Expansion.step1 x
    obtain ⟨v, hv⟩ := Units.first ha hx
    refine ⟨_, ⟨v, ⟨a, ha, hv⟩, rfl⟩, ?_⟩
    rintro s ⟨w, hw, rfl⟩
    rw [uz hw ⟨a, ha, hv⟩]
  · have zx : Zeros x 2 := toZ (by norm_num; norm_num at hx; exact hx)
    have zy : Zeros y 1 := toZ (by norm_num; norm_num at hy; exact hy)
    obtain ⟨a, ha, a0, a2⟩ := id zx
    obtain ⟨b, hb, b0, b1⟩ := id zy
    have x1 : rem x 1 = 0 := by rw [(rem_digits ha).1, a0 0 (by norm_num)]
    have x2 : rem x 2 = 0 := by
      rw [(rem_digits ha).2.1, a0 0 (by norm_num), a0 1 (by norm_num)]; norm_num
    have y1 : rem y 1 = 0 := by rw [(rem_digits hb).1, b0 0 (by norm_num)]
    have y2 : rem y 2 = b 1 * 3 := by
      rw [(rem_digits hb).2.1, b0 0 (by norm_num)]; norm_num
    have s1 : rem (x + y) 1 = 0 := by rw [rem_add', x1, y1]; norm_num
    have s2 : rem (x + y) 2 = b 1 * 3 := by
      have l := rem_lt y 2
      have p := rem_nonneg y 2
      rw [rem_add', x2, zero_add, Int.emod_eq_of_lt p l, y2]
    have zs : Zeros (x + y) 1 := by
      refine ofR ⟨fun i hi => ?_, by rw [s2]; omega⟩
      interval_cases i
      · exact rem_zero _
      · exact s1
    have zp : Zeros (x * y) 3 := by
      obtain ⟨u, ⟨u', hu⟩, ex⟩ := Units.step2 ha a0 a2
      obtain ⟨t, ⟨t', ht⟩, ey⟩ := Units.step2 hb b0 b1
      refine ofR (Units.zeros (u := u * t) ⟨u' * t', ?_⟩ (by rw [ex, ey]; ring))
      rw [mul_mul_mul_comm, hu, ht, one_mul]
    refine ⟨fun m => by simpa using only zs m, fun n => by simpa using only zp n,
      ⟨zx, zy, zs, zp⟩, fun b' c hb' hc => ?_⟩
    obtain rfl := (Expansion.step1 y).unique hb hb'
    have d := hc.succ 1
    norm_num at d
    rw [s1, s2] at d
    exact ⟨by omega, b1⟩

/-- Each of Mathlib's `p`-adic integers gives a system of remainders. -/
noncomputable def ofPadic (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Adic p :=
  RingHom.codRestrict (RingHom.pi fun n => PadicInt.toZModPow n) (Adic p) fun x n =>
    PadicInt.cast_toZModPow n (n + 1) n.le_succ x

/-- `digits-to-the-left/next-digits`, in the `5`-adic integers. Exactly one `x` with the last digit `2`
satisfies `x ^ 2 = -1`, and its next digits are `1` and then `2`. The two congruences of the explanation
and the numerical check are included. -/
theorem next_digits :
    (∃! x : Adic 5, x ^ 2 = -1 ∧ rem x 1 = 2) ∧
    (∀ (x : Adic 5) (a : ℕ → ℤ), x ^ 2 = -1 → IsExpansion x a → a 0 = 2 → a 1 = 1 ∧ a 2 = 2) ∧
    -- the explanation
    (∀ t : ℤ, ((2 + 5 * t) ^ 2 ≡ -1 [ZMOD 25] ↔ 5 ∣ 1 + 4 * t) ∧
      (0 ≤ t → t < 5 → (5 ∣ 1 + 4 * t ↔ t = 1))) ∧
    (∀ t : ℤ, ((7 + 25 * t) ^ 2 ≡ -1 [ZMOD 125] ↔ 5 ∣ 2 + 14 * t) ∧
      (0 ≤ t → t < 5 → (5 ∣ 2 + 14 * t ↔ t = 2))) ∧
    ((2 : ℤ) + 5 * 1 = 7 ∧ (7 : ℤ) + 25 * 2 = 57 ∧ (57 : ℤ) ^ 2 + 1 = 3250 ∧
      (3250 : ℤ) = 26 * 125) := by
  have s1 : ∀ t : ℤ, (2 + 5 * t) ^ 2 ≡ -1 [ZMOD 25] ↔ 5 ∣ 1 + 4 * t := fun t => by
    rw [show (2 + 5 * t) ^ 2 = 4 + 20 * t + 25 * t ^ 2 by ring]
    generalize t ^ 2 = u
    simp only [Int.ModEq]
    omega
  have s2 : ∀ t : ℤ, (7 + 25 * t) ^ 2 ≡ -1 [ZMOD 125] ↔ 5 ∣ 2 + 14 * t := fun t => by
    rw [show (7 + 25 * t) ^ 2 = 49 + 350 * t + 625 * t ^ 2 by ring]
    generalize t ^ 2 = u
    simp only [Int.ModEq]
    omega
  have sq : ∀ {x : Adic 5}, x ^ 2 = -1 → ∀ n, rem x n ^ 2 ≡ -1 [ZMOD 5 ^ n] := fun {x} h n => by
    have e := congrArg (cls n) h
    rw [map_pow, ← cast_rem, map_neg, map_one, ← Int.cast_pow, ← Int.cast_one, ← Int.cast_neg,
      cast_eq_iff] at e
    exact_mod_cast e
  refine ⟨?_, fun x a hx ha h0 => ?_, fun t => ⟨s1 t, fun _ _ => by omega⟩,
    fun t => ⟨s2 t, fun _ _ => by omega⟩, by norm_num⟩
  · obtain ⟨⟨i, ⟨hi, ri⟩, -⟩, d⟩ := Arche.Lessons.Padic.Squares.digits
    have h7 := (d i hi ri).1
    have r2 : rem (ofPadic 5 i) 2 = 7 := by
      refine rem_eq (r := 7) ?_ (by norm_num) (by norm_num)
      change PadicInt.toZModPow 2 i = _
      rw [h7]
      decide
    have r1 : rem (ofPadic 5 i) 1 = 2 := by
      have e := rem_succ (ofPadic 5 i) 1
      have b := rem_nonneg (ofPadic 5 i) 1
      have l := rem_lt (ofPadic 5 i) 1
      rw [r2] at e
      simp only [Int.ModEq] at e
      norm_num at e l
      omega
    have hx : ofPadic 5 i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    refine ⟨ofPadic 5 i, ⟨hx, r1⟩, fun y ⟨hy, l⟩ => ?_⟩
    refine ((Units.units 5).2.2 (y - ofPadic 5 i) (y + ofPadic 5 i)
      (by linear_combination hy - hx)).elim sub_eq_zero.mp fun h => ?_
    have e := rem_add' y (ofPadic 5 i) 1
    have z : rem (0 : Adic 5) 1 = 0 := by simpa using rem_int (g := 5) 0 1
    rw [h, z, l, r1] at e
    norm_num at e
  · have d := rem_digits ha
    have q2 := sq hx 2
    have q3 := sq hx 3
    have b1 := ha.1 1
    have b2 := ha.1 2
    rw [d.2.1, h0, show (2 : ℤ) + a 1 * (5 : ℕ) = 2 + 5 * a 1 by push_cast; ring] at q2
    have e1 : a 1 = 1 := by
      have := (s1 (a 1)).mp (by norm_num at q2; exact q2)
      push_cast at b1
      omega
    rw [d.2.2, h0, e1, show (2 : ℤ) + 1 * (5 : ℕ) + a 2 * (5 : ℕ) ^ 2 = 7 + 25 * a 2 by
      push_cast; ring] at q3
    have := (s2 (a 2)).mp (by norm_num at q3; exact q3)
    push_cast at b2
    exact ⟨e1, by omega⟩

/-- `digits-to-the-left/how-many-roots`, in the `7`-adic integers: `x ^ 2 = 2` has exactly two
solutions, one with the last digit `3` and one with the last digit `4`; `x ^ 2 = 3` has none, because `3`
is not a square modulo `7`; and `5x = 3` has exactly one. -/
theorem how_many_roots :
    {x : Adic 7 | x ^ 2 = 2}.ncard = 2 ∧ {x : Adic 7 | x ^ 2 = 3}.ncard = 0 ∧
    {x : Adic 7 | 5 * x = 3}.ncard = 1 ∧
    -- no solution, and not infinitely many
    {x : Adic 7 | x ^ 2 = 3} = ∅ ∧
    -- the explanation
    (univ.image (fun x : ZMod 7 => x ^ 2) = {0, 1, 2, 4} ∧ ∀ x : ZMod 7, x ^ 2 = 2 ↔ x = 3 ∨ x = 4) ∧
    (∃! x : Adic 7, x ^ 2 = 2 ∧ rem x 1 = 3) ∧ (∃! x : Adic 7, x ^ 2 = 2 ∧ rem x 1 = 4) ∧
    Unit (5 : Adic 7) := by
  obtain ⟨⟨x, ⟨hx, h3⟩, ux⟩, all, -, none⟩ := Seven.seven
  obtain ⟨-, -, -, ⟨ne, two⟩, -⟩ := all x hx h3
  have h4 : rem (-x) 1 = 4 := by
    have e := rem_add' (-x) x 1
    have z : rem (0 : Adic 7) 1 = 0 := by simpa using rem_int (g := 7) 0 1
    have b := rem_nonneg (-x) 1
    have l := rem_lt (-x) 1
    rw [neg_add_cancel, z, h3] at e
    norm_num at e l
    omega
  have empty : {x : Adic 7 | x ^ 2 = 3} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y hy => none ⟨y, hy⟩
  obtain ⟨q, hq, uq⟩ := Units.fractions (p := 7) 3 5 (by norm_num)
  obtain ⟨z, hz, -⟩ := Units.fractions (p := 7) 1 5 (by norm_num)
  push_cast at hq uq hz
  refine ⟨?_, by rw [empty, Set.ncard_empty], ?_, empty, Seven.mod_seven, ⟨x, ⟨hx, h3⟩, ux⟩,
    ⟨-x, ⟨by rw [neg_sq, hx], h4⟩, fun y ⟨hy, l⟩ => ?_⟩, ⟨z, hz⟩⟩
  · rw [show {x : Adic 7 | x ^ 2 = 2} = {x, -x} from Set.ext two, Set.ncard_pair ne.symm]
  · exact Set.ncard_eq_one.mpr ⟨q, Set.ext fun y => ⟨uq y, fun h => h ▸ hq⟩⟩
  · refine ((two y).mp hy).resolve_left fun e => ?_
    rw [e, h3] at l
    norm_num at l

end Arche.Drills.Items.DigitsToTheLeft
