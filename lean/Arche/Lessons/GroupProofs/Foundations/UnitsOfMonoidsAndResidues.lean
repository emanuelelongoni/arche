import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# The invertible elements of a monoid and the invertible residue classes

Invertibility is written out, as an element with a two-sided inverse, and the group of invertible
elements is built from the monoid laws.
-/

namespace Arche.Lessons.GroupProofs.Foundations.UnitsOfMonoidsAndResidues

/-- `a` has a two-sided inverse. -/
def Invertible {M : Type*} [Monoid M] (a : M) : Prop := ∃ b : M, a * b = 1 ∧ b * a = 1

section
variable {M : Type*} [Monoid M]

theorem invertible_one : Invertible (1 : M) := ⟨1, one_mul 1, one_mul 1⟩

/-- `b' a'` is an inverse of `a b`. -/
theorem Invertible.mul {a b : M} (ha : Invertible a) (hb : Invertible b) :
    Invertible (a * b) := by
  obtain ⟨a', h1, h2⟩ := ha
  obtain ⟨b', h3, h4⟩ := hb
  refine ⟨b' * a', ?_, ?_⟩
  · calc a * b * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
      _ = 1 := by rw [h3, mul_one, h1]
  · calc b' * a' * (a * b) = b' * (a' * a) * b := by simp only [mul_assoc]
      _ = 1 := by rw [h2, mul_one, h4]

theorem invertible_of_inverse {a a' : M} (h1 : a * a' = 1) (h2 : a' * a = 1) : Invertible a' :=
  ⟨a, h2, h1⟩

/-- The group of the invertible elements, with the operation of `M`. -/
@[reducible]
noncomputable def unitGroup (M : Type*) [Monoid M] : Group {a : M // Invertible a} where
  mul x y := ⟨x.1 * y.1, x.2.mul y.2⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one := ⟨1, invertible_one⟩
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv x := ⟨x.2.choose, invertible_of_inverse x.2.choose_spec.1 x.2.choose_spec.2⟩
  inv_mul_cancel x := Subtype.ext x.2.choose_spec.2
end

/-- Atom `grp.foundations.units-of-a-monoid.proof-invertibles-are-closed`. The identity, products
and inverses of invertible elements are invertible, by the computations of the prose, and the group
laws are inherited from `M`. -/
theorem units_of_a_monoid (M : Type*) [Monoid M] :
    Invertible (1 : M) ∧ (∀ a b : M, Invertible a → Invertible b → Invertible (a * b)) ∧
    (∀ a a' : M, a * a' = 1 → a' * a = 1 → Invertible a') ∧
    ∃ I : Group {a : M // Invertible a},
      (∀ x y, (I.mul x y : M) = x * y) ∧ (I.one : M) = 1 ∧
      (∀ x : {a : M // Invertible a}, (x : M) * (I.inv x : M) = 1 ∧ (I.inv x : M) * x = 1) ∧
      ((∀ a b : M, a * b = b * a) → ∀ x y, I.mul x y = I.mul y x) :=
  ⟨invertible_one, fun _ _ => Invertible.mul, fun _ _ => invertible_of_inverse, unitGroup M,
    fun _ _ => rfl, rfl, fun x => x.2.choose_spec, fun h x y => Subtype.ext (h x.1 y.1)⟩

/-! ### Residue classes -/

/-- The claim of `grp.foundations.units-mod-n-form-a-group`: the criterion, with the remark that it
depends only on the class; the abelian group; and its order. -/
def UnitsModClaim (n : ℕ) : Prop :=
  ((∀ a : ℤ, Invertible (a : ZMod n) ↔ Int.gcd a n = 1) ∧
    ∀ a k : ℤ, Int.gcd (a + k * n) n = Int.gcd a n) ∧
  (∃ I : CommGroup {x : ZMod n // Invertible x},
    (∀ x y, (I.mul x y : ZMod n) = x * y) ∧ (I.one : ZMod n) = 1) ∧
  Nat.card {x : ZMod n // Invertible x} = {a : ℕ | 1 ≤ a ∧ a ≤ n ∧ Nat.gcd a n = 1}.ncard

/-- The classes of `1, …, n` are all the classes, each once. -/
theorem classes_once {n : ℕ} (hn : 1 ≤ n) :
    (∀ a b : ℕ, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → (a : ZMod n) = b → a = b) ∧
    ∀ x : ZMod n, ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ (a : ZMod n) = x := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro a b ha han hb hbn h
    have h' : a % n = b % n := (ZMod.natCast_eq_natCast_iff' a b n).mp h
    rcases han.eq_or_lt with rfl | h1 <;> rcases hbn.eq_or_lt with h2 | h2
    · exact h2.symm
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at h'; omega
    · subst h2; rw [Nat.mod_self, Nat.mod_eq_of_lt h1] at h'; omega
    · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
  · intro x
    by_cases h : x.val = 0
    · refine ⟨n, hn, le_rfl, ?_⟩
      rw [ZMod.natCast_self, (ZMod.val_eq_zero x).mp h]
    · exact ⟨x.val, by omega, (ZMod.val_lt x).le, ZMod.natCast_zmod_val x⟩

/-- The last step of both proofs: from the criterion to the group and its order. -/
theorem claim_of_criterion {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ a : ℤ, Invertible (a : ZMod n) ↔ Int.gcd a n = 1) : UnitsModClaim n := by
  refine ⟨⟨h, fun a k => ?_⟩, ?_, ?_⟩
  · simp
  · obtain ⟨-, -, -, I, hmul, hone, -, hcomm⟩ := units_of_a_monoid (ZMod n)
    exact ⟨{ I with mul_comm := hcomm mul_comm }, hmul, hone⟩
  · have h' : ∀ a : ℕ, Invertible (a : ZMod n) ↔ Nat.gcd a n = 1 := fun a => by
      have := h a
      rwa [Int.cast_natCast, Int.gcd_natCast_natCast] at this
    obtain ⟨inj, surj⟩ := classes_once hn
    symm
    change _ = Nat.card ({x : ZMod n | Invertible x} : Set (ZMod n))
    rw [Nat.card_coe_set_eq]
    refine Set.ncard_congr (fun a _ => (a : ZMod n)) ?_ ?_ ?_
    · rintro a ⟨-, -, ha⟩
      exact (h' a).mpr ha
    · rintro a b ⟨ha, han, -⟩ ⟨hb, hbn, -⟩ hab
      exact inj a b ha han hb hbn hab
    · intro x hx
      obtain ⟨a, ha, han, rfl⟩ := surj x
      exact ⟨a, ⟨ha, han, (h' a).mp hx⟩, rfl⟩

/-- Atom `grp.foundations.units-mod-n-form-a-group.proof-bezout`. A Bézout equation `ua + vn = 1`
gives the inverse `[u]`; conversely `ab - 1 = qn` shows that a common divisor of `a` and `n` divides
1. The group comes from the theorem on monoids and the order from the classes of `1, …, n`. -/
theorem units_mod_by_bezout (n : ℕ) (hn : 1 ≤ n) : UnitsModClaim n := by
  refine claim_of_criterion hn fun a => ⟨?_, ?_⟩
  · rintro ⟨x, hx, -⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
    have h1 : ((1 : ℤ) : ZMod n) = ((a * b : ℤ) : ZMod n) := by push_cast; exact hx.symm
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    have hd : ((Int.gcd a n : ℕ) : ℤ) ∣ 1 := by
      have e : (1 : ℤ) = a * b - n * q := by linarith
      rw [e]
      exact dvd_sub ((Int.gcd_dvd_left a n).mul_right b) ((Int.gcd_dvd_right a n).mul_right q)
    exact Nat.dvd_one.mp (by exact_mod_cast hd)
  · intro h
    have hb := Int.gcd_eq_gcd_ab a n
    rw [h] at hb
    have hinv : (a : ZMod n) * (Int.gcdA a n : ZMod n) = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod n) hb
      push_cast at this
      rw [ZMod.natCast_self, zero_mul, add_zero] at this
      exact this.symm
    exact ⟨_, hinv, by rw [mul_comm]; exact hinv⟩

/-- The fact of arithmetic in Proof B, by comparing exponents of primes: if `n ∣ a m` and
`gcd (a, n) = 1`, then `n ∣ m`. -/
theorem dvd_of_dvd_mul {n a m : ℕ} (hgcd : Nat.gcd a n = 1) (h : n ∣ a * m) : n ∣ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero n
  rcases eq_or_ne n 1 with rfl | hn1
  · exact one_dvd m
  have ha : a ≠ 0 := by
    rintro rfl
    exact hn1 (by simpa using hgcd)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hpn : p ∣ n := (dvd_pow_self p hk.ne').trans hpk
  have hpa : ¬ p ∣ a := fun hpa =>
    hp.one_lt.ne' (Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd hpa hpn))
  have hle : k ≤ (a * m).factorization p :=
    (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha hm)).mp (hpk.trans h)
  rw [Nat.factorization_mul ha hm, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpa, zero_add] at hle
  exact (hp.pow_dvd_iff_le_factorization hm).mpr hle

/-- Atom `grp.foundations.units-mod-n-form-a-group.proof-injective-multiplication`. If `a` and `n`
are coprime, multiplication by `[a]` is injective on a finite set, so it reaches `[1]`. If their
greatest common divisor `d` exceeds 1, it sends `[n/d] ≠ [0]` and `[0]` to `[0]`, while
multiplication by an invertible class is injective. -/
theorem units_mod_by_injective_multiplication (n : ℕ) (hn : 1 ≤ n) : UnitsModClaim n := by
  have : NeZero n := ⟨by omega⟩
  refine claim_of_criterion hn fun a => ⟨?_, ?_⟩
  · rintro ⟨u, -, hu⟩
    by_contra hd
    have hinj : Function.Injective fun x : ZMod n => (a : ZMod n) * x := by
      intro x y hxy
      calc x = u * (a * x) := by rw [← mul_assoc, hu, one_mul]
        _ = u * (a * y) := congrArg (u * ·) hxy
        _ = y := by rw [← mul_assoc, hu, one_mul]
    have hdn : Int.gcd a n ∣ n := by exact_mod_cast Int.gcd_dvd_right a n
    obtain ⟨c, hc⟩ := Int.gcd_dvd_left a n
    obtain ⟨m, hm⟩ := hdn
    have hd0 : 0 < Int.gcd a n := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hm; omega
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hm; omega
    have hmn : m < n := by
      have h2 : 2 ≤ Int.gcd a n := by omega
      nlinarith
    -- `m = n / d`, and `a m = (a / d) n`
    have hzero : (a : ZMod n) * (m : ZMod n) = a * 0 := by
      have e : a * (m : ℤ) = c * (n : ℤ) := by
        have hm' : (n : ℤ) = (Int.gcd a n : ℤ) * m := by exact_mod_cast hm
        calc a * (m : ℤ) = (Int.gcd a n : ℤ) * c * m := by rw [← hc]
          _ = c * ((Int.gcd a n : ℤ) * m) := by ring
          _ = c * (n : ℤ) := by rw [← hm']
      have := congrArg (Int.cast : ℤ → ZMod n) e
      push_cast at this
      rw [this, ZMod.natCast_self, mul_zero, mul_zero]
    have h0 : (m : ZMod n) = 0 := hinj hzero
    exact absurd (Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m n).mp h0)) (by omega)
  · intro hgcd
    have hinj : Function.Injective fun x : ZMod n => (a : ZMod n) * x := by
      intro x y hxy
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
      have h1 : ((a * x : ℤ) : ZMod n) = ((a * y : ℤ) : ZMod n) := by push_cast; exact hxy
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
      rw [← mul_sub, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at h2
      have h3 : n ∣ (y - x).natAbs := dvd_of_dvd_mul hgcd h2
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (Int.natCast_dvd.mpr h3)
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj 1
    exact ⟨u, hu, by rw [mul_comm]; exact hu⟩

end Arche.Lessons.GroupProofs.Foundations.UnitsOfMonoidsAndResidues
