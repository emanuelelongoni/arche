import Arche.Lessons.Next.N1Gaussian.Discs
import Arche.Lessons.Next.N1Gaussian.FromRoot

/-!
# Which prime numbers are values of the five forms?
-/

namespace Arche.Lessons.Next.N1Gaussian.FiveForms

open QuadraticAlgebra Shared Arche.Lessons.Rings.Euclid Discs

/-! ## Step 1: the equivalence -/

/-- In a Euclidean ring every ideal has one generator, so a prime number is a value of the norm
exactly if the polynomial has a root modulo `p`. -/
theorem value_iff_root {t k : ℤ} (hd : t ^ 2 < 4 * k)
    (E : haveI := isDomain hd; IsPair (size t k)) {p : ℕ} (hp : p.Prime) :
    (∃ x y : ℤ, x ^ 2 + t * x * y + k * y ^ 2 = p) ↔ ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - t * a + k := by
  have := isDomain hd
  obtain ⟨θ, hθ⟩ := exists_root t k
  refine ((FromRoot.prime_from_root hd hθ).2 p hp).2.2 fun I => ?_
  obtain ⟨π, hπ, _⟩ := (generator (R t k)).2 ⟨_, E⟩ I
  exact ⟨π, hπ⟩

/-! ## Step 2: odd primes -/

/-- For `X² + n` the condition is the same in other words. -/
theorem square_plain (p : ℕ) (n : ℤ) :
    (∃ a : ℤ, (p : ℤ) ∣ a ^ 2 + n) ↔ IsSquare ((-n : ℤ) : ZMod p) := by
  constructor
  · rintro ⟨a, ha⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ha
    push_cast at this
    exact ⟨a, by push_cast; linear_combination -this⟩
  · rintro ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨a, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_⟩
    push_cast at hc ⊢
    linear_combination -hc

/-- For `X² - X + k` use `4(X² - X + k) = (2X - 1)² + m` with `m = 4k - 1`. -/
theorem square_half {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {k m : ℤ} (hm : m = 4 * k - 1) :
    (∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - a + k) ↔ IsSquare ((-m : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have key (a : ZMod p) : 4 * (a ^ 2 - a + k) = (2 * a - 1) ^ 2 + m := by
    rw [hm]; push_cast; ring
  constructor
  · rintro ⟨a, ha⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ha
    push_cast at h0
    exact ⟨2 * a - 1, by push_cast; linear_combination key a - 4 * h0⟩
  · rintro ⟨c, hc⟩
    -- solve `2a - 1 = c`
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective ((c + 1) / 2)
    refine ⟨a, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ?_⟩
    have hc' : c = 2 * (a : ZMod p) - 1 := by rw [ha]; field_simp; ring
    push_cast at hc ⊢
    have h4 : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero two two
    apply (mul_eq_zero.1 _).resolve_left h4
    rw [key, ← hc']
    linear_combination -hc

/-! ## The table -/

/-- One line of the table: the form `F` takes the value `p` at integers if and only if the
polynomial `f` has a root modulo `p`, and for odd `p` this means that `c` is a square modulo `p`
(where `0` is a square). -/
def Line (p : ℕ) (F : ℤ → ℤ → ℤ) (f : ℤ → ℤ) (c : ℤ) : Prop :=
  ((∃ x y : ℤ, F x y = p) ↔ ∃ a : ℤ, (p : ℤ) ∣ f a) ∧
  (p ≠ 2 → ((∃ x y : ℤ, F x y = p) ↔ IsSquare (c : ZMod p)))

theorem line_plain {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n = 1 ∨ n = 2) :
    Line p (fun x y => x ^ 2 + n * y ^ 2) (fun X => X ^ 2 + n) (-n) := by
  have hd : (0 : ℤ) ^ 2 < 4 * n := by omega
  have h := value_iff_root hd (without_halves hn hd) hp
  simp only [zero_mul, add_zero, sub_zero] at h
  exact ⟨h, fun _ => h.trans (square_plain p n)⟩

theorem line_half {p : ℕ} (hp : p.Prime) {m : ℕ} {k : ℤ} (hm : m = 3 ∨ m = 7 ∨ m = 11)
    (hk : (m : ℤ) = 4 * k - 1) :
    Line p (fun x y => x ^ 2 + x * y + k * y ^ 2) (fun X => X ^ 2 - X + k) (-m) := by
  have h4 : m % 4 = 3 := by omega
  obtain rfl : k = ((m + 1) / 4 : ℕ) := by omega
  have h := value_iff_root (disc h4) ((discs h4).2.2.2.mpr hm) hp
  simp only [one_mul] at h
  exact ⟨h, fun h2 => h.trans (square_half hp h2 hk)⟩

/-- `ring.quadratic.five-forms.proof`. The five lines of the table for a prime number `p`, the
prime `2`, which is a value of the first, second and fourth form only, and the example
`-2 ≡ 3²` modulo `11`, `11 = 3² + 2 · 1²`. -/
theorem five_forms :
    (∀ p : ℕ, p.Prime →
      Line p (fun x y => x ^ 2 + y ^ 2) (fun X => X ^ 2 + 1) (-1) ∧
      Line p (fun x y => x ^ 2 + 2 * y ^ 2) (fun X => X ^ 2 + 2) (-2) ∧
      Line p (fun x y => x ^ 2 + x * y + y ^ 2) (fun X => X ^ 2 - X + 1) (-3) ∧
      Line p (fun x y => x ^ 2 + x * y + 2 * y ^ 2) (fun X => X ^ 2 - X + 2) (-7) ∧
      Line p (fun x y => x ^ 2 + x * y + 3 * y ^ 2) (fun X => X ^ 2 - X + 3) (-11)) ∧
    ((∃ x y : ℤ, x ^ 2 + y ^ 2 = 2) ∧ (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = 2) ∧
      (¬ ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = 2) ∧ (∃ x y : ℤ, x ^ 2 + x * y + 2 * y ^ 2 = 2) ∧
      ¬ ∃ x y : ℤ, x ^ 2 + x * y + 3 * y ^ 2 = 2) ∧
    (-2 : ℤ) ≡ 3 ^ 2 [ZMOD 11] ∧ (11 : ℤ) = 3 ^ 2 + 2 * 1 ^ 2 := by
  have table : ∀ p : ℕ, p.Prime →
      Line p (fun x y => x ^ 2 + y ^ 2) (fun X => X ^ 2 + 1) (-1) ∧
      Line p (fun x y => x ^ 2 + 2 * y ^ 2) (fun X => X ^ 2 + 2) (-2) ∧
      Line p (fun x y => x ^ 2 + x * y + y ^ 2) (fun X => X ^ 2 - X + 1) (-3) ∧
      Line p (fun x y => x ^ 2 + x * y + 2 * y ^ 2) (fun X => X ^ 2 - X + 2) (-7) ∧
      Line p (fun x y => x ^ 2 + x * y + 3 * y ^ 2) (fun X => X ^ 2 - X + 3) (-11) := by
    intro p hp
    have l1 := line_plain hp (n := 1) (by norm_num)
    have l2 := line_plain hp (n := 2) (by norm_num)
    have l3 := line_half hp (m := 3) (k := 1) (by norm_num) (by norm_num)
    have l4 := line_half hp (m := 7) (k := 2) (by norm_num) (by norm_num)
    have l5 := line_half hp (m := 11) (k := 3) (by norm_num) (by norm_num)
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at l1 l2 l3 l4 l5
    exact ⟨l1, l2, l3, l4, l5⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := table 2 Nat.prime_two
  -- Step 3: `X² - X` is even at all integers
  have even (a : ℤ) : a ^ 2 - a = 2 * (a * (a - 1) / 2) := by
    have := Int.even_mul_pred_self a
    rw [Int.mul_ediv_cancel' this.two_dvd]; ring
  refine ⟨table, ⟨t1.1.2 ⟨1, by norm_num⟩, t2.1.2 ⟨0, by norm_num⟩, fun h => ?_,
    t4.1.2 ⟨0, by norm_num⟩, fun h => ?_⟩, by decide, by norm_num⟩
  · obtain ⟨a, ha⟩ := t3.1.1 h
    have := even a
    simp only [Nat.cast_ofNat] at ha
    omega
  · obtain ⟨a, ha⟩ := t5.1.1 h
    have := even a
    simp only [Nat.cast_ofNat] at ha
    omega

end Arche.Lessons.Next.N1Gaussian.FiveForms
