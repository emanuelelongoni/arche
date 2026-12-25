import Mathlib.Data.Int.ModEq
import Arche.Lessons.First.W8Digits.System

/-! # Numbers that end like their own squares -/

namespace Arche.Lessons.First.W8Digits.Ten

open Arche.Lessons.First.W8Digits.System

theorem coprime (n : ℕ) : IsCoprime ((2 : ℤ) ^ n) (5 ^ n) :=
  IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by decide))

theorem ten_pow (n : ℕ) : (10 : ℤ) ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num

/-- The congruences modulo `2 ^ n` and `5 ^ n` together are the congruence modulo `10 ^ n`. -/
theorem both {a b : ℤ} {n : ℕ} :
    a ≡ b [ZMOD 10 ^ n] ↔ a ≡ b [ZMOD 2 ^ n] ∧ a ≡ b [ZMOD 5 ^ n] := by
  rw [ten_pow]
  refine ⟨fun h => ⟨h.of_dvd (dvd_mul_right _ _), h.of_dvd (dvd_mul_left _ _)⟩, fun h => ?_⟩
  exact Int.modEq_iff_dvd.mpr ((coprime n).mul_dvd h.1.dvd h.2.dvd)

/-- The Chinese remainder theorem for `2 ^ n` and `5 ^ n`: exactly one integer from `0` to
`10 ^ n - 1` has prescribed remainders. -/
theorem crt (n : ℕ) (a b : ℤ) :
    ∃! e : ℤ, (0 ≤ e ∧ e < 10 ^ n) ∧ e ≡ a [ZMOD 2 ^ n] ∧ e ≡ b [ZMOD 5 ^ n] := by
  have pos : (0 : ℤ) < 10 ^ n := by positivity
  obtain ⟨u, v, h⟩ := coprime n
  have m := both.mp (Int.mod_modEq (a * (v * 5 ^ n) + b * (u * 2 ^ n)) (10 ^ n))
  refine ⟨(a * (v * 5 ^ n) + b * (u * 2 ^ n)) % 10 ^ n,
    ⟨⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩, m.1.trans ?_, m.2.trans ?_⟩, ?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨(a - b) * u, by linear_combination (-a) * h⟩
  · exact Int.modEq_iff_dvd.mpr ⟨(b - a) * v, by linear_combination (-b) * h⟩
  · rintro e ⟨he, h2, h5⟩
    have := both.mpr ⟨h2.trans (m.1.trans ?_).symm, h5.trans (m.2.trans ?_).symm⟩
    · exact (Int.emod_eq_of_lt he.1 he.2).symm.trans (this.trans (Int.mod_modEq _ _))
    · exact Int.modEq_iff_dvd.mpr ⟨(a - b) * u, by linear_combination (-a) * h⟩
    · exact Int.modEq_iff_dvd.mpr ⟨(b - a) * v, by linear_combination (-b) * h⟩

/-- The property that defines `eₙ`. -/
def IsE (n : ℕ) (e : ℤ) : Prop :=
  (0 ≤ e ∧ e < 10 ^ n) ∧ e ≡ 1 [ZMOD 2 ^ n] ∧ e ≡ 0 [ZMOD 5 ^ n]

/-- The `eₙ` fit together, so they are the remainders of a `10`-adic integer. -/
theorem exists_e : ∃ e : Adic 10, ∀ n, IsE n (rem e n) := by
  have ex : ∀ n, ∃ e, IsE n e := fun n => (crt n 1 0).exists
  choose e he using ex
  have fit : ∀ n, e (n + 1) ≡ e n [ZMOD ((10 : ℕ) : ℤ) ^ n] := fun n =>
    both.mpr ⟨((he (n + 1)).2.1.of_dvd (pow_dvd_pow _ n.le_succ)).trans (he n).2.1.symm,
      ((he (n + 1)).2.2.of_dvd (pow_dvd_pow _ n.le_succ)).trans (he n).2.2.symm⟩
  refine ⟨mk e fit, fun n => ?_⟩
  rw [rem_mk (he n).1.1 (by exact_mod_cast (he n).1.2)]
  exact he n

/-- The first six remainders. -/
theorem first_ones {e : Adic 10} (he : ∀ n, IsE n (rem e n)) :
    rem e 1 = 5 ∧ rem e 2 = 25 ∧ rem e 3 = 625 ∧ rem e 4 = 625 ∧ rem e 5 = 90625 ∧
      rem e 6 = 890625 := by
  have u : ∀ n r, IsE n r → rem e n = r := fun n r h => (crt n 1 0).unique (he n) h
  refine ⟨u _ _ ?_, u _ _ ?_, u _ _ ?_, u _ _ ?_, u _ _ ?_, u _ _ ?_⟩ <;>
    exact ⟨by norm_num, by decide, by decide⟩

/-- `eₙ (eₙ - 1)` is divisible by `5 ^ n` and by `2 ^ n`, so by `10 ^ n`. -/
theorem idempotent {e : Adic 10} (he : ∀ n, IsE n (rem e n)) : e * (e - 1) = 0 := by
  refine ext_cls fun n => ?_
  have h2 : (2 : ℤ) ^ n ∣ rem e n - 1 := (he n).2.1.symm.dvd
  have h5 : (5 : ℤ) ^ n ∣ rem e n := Int.modEq_zero_iff_dvd.mp (he n).2.2
  have h : ((10 : ℕ) : ℤ) ^ n ∣ rem e n * (rem e n - 1) := by
    push_cast
    rw [ten_pow, mul_comm (rem e n)]
    exact mul_dvd_mul h2 h5
  have := cast_eq_iff.mpr (Int.modEq_zero_iff_dvd.mpr h)
  push_cast at this
  rwa [cast_rem] at this

/-- For `h ∣ g` a system modulo the powers of `g` gives one modulo the powers of `h`. -/
def down {g h : ℕ} [g.AtLeastTwo] [h.AtLeastTwo] (d : h ∣ g) : Adic g →+* Adic h :=
  RingHom.codRestrict
    (RingHom.pi fun n => (ZMod.castHom (pow_dvd_pow_of_dvd d n) (ZMod (h ^ n))).comp (cls n))
    (Adic h) fun x n => by
      have e : ∀ m, (RingHom.pi fun n => (ZMod.castHom (pow_dvd_pow_of_dvd d n)
          (ZMod (h ^ n))).comp (cls n)) x m = ((rem x m : ℤ) : ZMod (h ^ m)) := fun m => by
        rw [RingHom.pi_apply, RingHom.comp_apply, ← cast_rem, map_intCast]
      rw [e, e, map_intCast]
      refine cast_eq_iff.mpr ((rem_succ x n).of_dvd (pow_dvd_pow_of_dvd ?_ n))
      exact_mod_cast d

theorem cls_down {g h : ℕ} [g.AtLeastTwo] [h.AtLeastTwo] (d : h ∣ g) (x : Adic g) (n : ℕ) :
    cls n (down d x) = ((rem x n : ℤ) : ZMod (h ^ n)) := by
  change ZMod.castHom (pow_dvd_pow_of_dvd d n) (ZMod (h ^ n)) (cls n x) = _
  rw [← cast_rem, map_intCast]

/-- A `10`-adic integer gives a pair, one system modulo the powers of `2` and one modulo the powers
of `5`. -/
def pair : Adic 10 →+* Adic 2 × Adic 5 :=
  (down (by norm_num : 2 ∣ 10)).prod (down (by norm_num : 5 ∣ 10))

/-- It is the same as this pair. -/
theorem pair_bijective : Function.Bijective pair := by
  constructor
  · intro x y h
    refine ext_cls fun n => ?_
    have h2 := congrArg (cls n) (congrArg Prod.fst h)
    have h5 := congrArg (cls n) (congrArg Prod.snd h)
    change cls n (down _ x) = cls n (down _ y) at h2 h5
    rw [cls_down, cls_down, cast_eq_iff] at h2 h5
    rw [← cast_rem, ← cast_rem y]
    exact cast_eq_iff.mpr (both.mpr ⟨h2, h5⟩)
  · rintro ⟨y, z⟩
    have ex := fun n => (crt n (rem y n) (rem z n)).exists
    choose r hr using ex
    have fit : ∀ n, r (n + 1) ≡ r n [ZMOD ((10 : ℕ) : ℤ) ^ n] := fun n => both.mpr
      ⟨((hr (n + 1)).2.1.of_dvd (pow_dvd_pow _ n.le_succ)).trans
          ((rem_succ y n).trans (hr n).2.1.symm),
        ((hr (n + 1)).2.2.of_dvd (pow_dvd_pow _ n.le_succ)).trans
          ((rem_succ z n).trans (hr n).2.2.symm)⟩
    have e : ∀ n, rem (mk r fit) n = r n := fun n =>
      rem_mk (hr n).1.1 (by exact_mod_cast (hr n).1.2)
    refine ⟨mk r fit, Prod.ext (ext_cls fun n => ?_) (ext_cls fun n => ?_)⟩
    · change cls n (down _ _) = cls n y
      rw [cls_down, e, ← cast_rem]
      exact cast_eq_iff.mpr (hr n).2.1
    · change cls n (down _ _) = cls n z
      rw [cls_down, e, ← cast_rem]
      exact cast_eq_iff.mpr (hr n).2.2

theorem pair_e {e : Adic 10} (he : ∀ n, IsE n (rem e n)) : pair e = (1, 0) := by
  refine Prod.ext (ext_cls fun n => ?_) (ext_cls fun n => ?_)
  · change cls n (down _ e) = _
    rw [cls_down, map_one, ← Int.cast_one]
    exact cast_eq_iff.mpr (he n).2.1
  · change cls n (down _ e) = _
    rw [cls_down, map_zero, ← Int.cast_zero]
    exact cast_eq_iff.mpr (he n).2.2

/-- The digit `5` is not `0`, and still it has no inverse modulo `10`; in a prime base every digit
except `0` has an inverse. -/
theorem breaks : (¬ ∃ z : ℤ, 5 * z ≡ 1 [ZMOD 10]) ∧
    ∀ p : ℕ, p.Prime → ∀ c : ℤ, 0 < c → c < p → ∃ z : ℤ, c * z ≡ 1 [ZMOD p] := by
  constructor
  · rintro ⟨z, hz⟩
    simp only [Int.ModEq] at hz
    omega
  · intro p hp c h0 h1
    have cop : IsCoprime (p : ℤ) c := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
      fun d => absurd (Int.le_of_dvd h0 d) (by omega)
    obtain ⟨u, v, h⟩ := cop
    exact ⟨v, Int.modEq_iff_dvd.mpr ⟨u, by linear_combination -h⟩⟩

/-- Certifies `nt.digits.false-ten.witness`. The number `e` with `eₙ ≡ 1` modulo `2 ^ n` and
`eₙ ≡ 0` modulo `5 ^ n` satisfies `e (e - 1) = 0`, and neither factor is `0`. The rest is the last
part: the pairs. -/
theorem witness :
    (∀ n, ∃! r, IsE n r) ∧
    ∃ e : Adic 10, (∀ n, IsE n (rem e n)) ∧
      (rem e 1 = 5 ∧ rem e 2 = 25 ∧ rem e 3 = 625 ∧ rem e 4 = 625 ∧ rem e 5 = 90625 ∧
        rem e 6 = 890625) ∧
      e * (e - 1) = 0 ∧ e ≠ 0 ∧ e ≠ 1 ∧
      Function.Bijective pair ∧ pair e = (1, 0) ∧ pair (1 - e) = (0, 1) ∧
      rem (1 - e) 6 = 109376 := by
  obtain ⟨e, he⟩ := exists_e
  have f := first_ones he
  have small : ∀ c : ℤ, 0 ≤ c → c < 10 → rem (c : Adic 10) 1 = c := fun c h0 h1 =>
    rem_eq (map_intCast _ _) h0 (by norm_num; exact h1)
  refine ⟨fun n => crt n 1 0, e, he, f, idempotent he, fun h => ?_, fun h => ?_, pair_bijective,
    pair_e he, ?_, ?_⟩
  · have := small 0 (by norm_num) (by norm_num)
    rw [Int.cast_zero, ← h, f.1] at this
    norm_num at this
  · have := small 1 (by norm_num) (by norm_num)
    rw [Int.cast_one, ← h, f.1] at this
    norm_num at this
  · rw [map_sub, map_one, pair_e he]
    ext <;> simp
  · rw [rem_eq_emod (r := 1 - rem e 6)
      (by rw [map_sub, map_one, Int.cast_sub, cast_rem, Int.cast_one]), f.2.2.2.2.2]
    norm_num

/-- The claim `nt.digits.false-ten`, for every base `g ≥ 2`, is false. -/
theorem refuted : ¬ ∀ (g : ℕ) [g.AtLeastTwo] (x y : Adic g), x * y = 0 → x = 0 ∨ y = 0 := by
  intro h
  obtain ⟨-, e, -, -, h0, h1, h2, -⟩ := witness
  exact (h 10 e (e - 1) h0).elim h1 fun h => h2 (sub_eq_zero.mp h)

end Arche.Lessons.First.W8Digits.Ten
