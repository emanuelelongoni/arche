import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
Euclid's algorithm, Bézout's identity and Euclid's lemma, for the atoms
`nt.division.euclid.proof`, `nt.division.eg-euclid` and `nt.division.coprime-divisor.proof`.

The greatest common divisor is first defined by size, as in `nt.division.divides`. Everything is
proved for this notion; only then is it identified with `Int.gcd` (`isGcd_gcd`).

For use in other files: `isGcd_gcd`, `bezout`, `bezout_one`, `dvd_of_coprime`, `mul_dvd_of_coprime`,
`prime_dvd_prod`.
-/

namespace Arche.Lessons.First.W8Division.Euclid

/-- The greatest common divisor by size: the greatest member of the set of common divisors if `a`
and `b` are not both `0`, and `0` if they are. -/
def IsGcd (a b d : ℤ) : Prop :=
  (a = 0 ∧ b = 0 ∧ d = 0) ∨ (¬(a = 0 ∧ b = 0) ∧ IsGreatest {t : ℤ | t ∣ a ∧ t ∣ b} d)

theorem IsGcd.unique {a b d e : ℤ} (hd : IsGcd a b d) (he : IsGcd a b e) : d = e := by
  rcases hd with ⟨ha, hb, rfl⟩ | ⟨h, hd⟩ <;> rcases he with ⟨ha', hb', rfl⟩ | ⟨h', he⟩
  · rfl
  · exact absurd ⟨ha, hb⟩ h'
  · exact absurd ⟨ha', hb'⟩ h
  · exact hd.unique he

/-- The greatest common divisor depends only on the set of common divisors. -/
theorem IsGcd.congr {a b a' b' d : ℤ} (h : ∀ t : ℤ, (t ∣ a ∧ t ∣ b) ↔ (t ∣ a' ∧ t ∣ b')) :
    IsGcd a b d ↔ IsGcd a' b' d := by
  have h0 : (a = 0 ∧ b = 0) ↔ (a' = 0 ∧ b' = 0) := by simpa using h 0
  have hs : {t : ℤ | t ∣ a ∧ t ∣ b} = {t : ℤ | t ∣ a' ∧ t ∣ b'} := Set.ext h
  unfold IsGcd
  rw [hs, h0, ← and_assoc, ← and_assoc, h0]

/-- The greatest divisor of `c > 0` is `c`, and all divisors of `c` divide `0`. -/
theorem isGcd_zero {c : ℤ} (hc : 0 < c) : IsGcd c 0 c :=
  .inr ⟨fun h => hc.ne' h.1, ⟨dvd_refl c, dvd_zero c⟩, fun _ ht => Int.le_of_dvd hc ht.1⟩

/-- Step 1. -/
theorem same_divisors {a b q r : ℤ} (h : a = q * b + r) (t : ℤ) :
    (t ∣ a ∧ t ∣ b) ↔ (t ∣ b ∧ t ∣ r) := by
  constructor
  · rintro ⟨ha, hb⟩
    have hr : r = a - q * b := by rw [h]; ring
    exact ⟨hb, hr ▸ dvd_sub ha (hb.mul_left q)⟩
  · rintro ⟨hb, hr⟩
    exact ⟨h ▸ dvd_add (hb.mul_left q) hr, hb⟩

/-- `r 0 = a`, `r 1 = b`, and as long as no remainder `r 1, …, r (i + 1)` is `0`, the next one comes
from the division with remainder `r i = q (i + 1) * r (i + 1) + r (i + 2)`. -/
structure Run (a b : ℤ) (q r : ℕ → ℤ) : Prop where
  zero : r 0 = a
  one : r 1 = b
  step : ∀ i, (∀ j ≤ i, r (j + 1) ≠ 0) →
    r i = q (i + 1) * r (i + 1) + r (i + 2) ∧ 0 ≤ r (i + 2) ∧ r (i + 2) < r (i + 1)

/-- `r (N + 1)` is the first remainder that is `0`. (`r 1 = b` is not `0`, so `N ≥ 1`.) -/
def FirstZero (r : ℕ → ℤ) (N : ℕ) : Prop := r (N + 1) = 0 ∧ ∀ j < N, r (j + 1) ≠ 0

/-- The pairs `(r i, r (i + 1))` that the algorithm produces. -/
def pairs (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a, b)
  | i + 1 => ((pairs a b i).2, (pairs a b i).1 % (pairs a b i).2)

/-- The algorithm can be carried out, by division with remainder. -/
theorem exists_run {a b : ℤ} (hb : 1 ≤ b) : ∃ q r : ℕ → ℤ, Run a b q r := by
  refine ⟨fun i => (pairs a b (i - 1)).1 / (pairs a b (i - 1)).2, fun i => (pairs a b i).1,
    rfl, rfl, ?_⟩
  have key : ∀ i, (∀ j ≤ i, (pairs a b (j + 1)).1 ≠ 0) → 0 < (pairs a b i).2 := by
    intro i
    induction i with
    | zero => intro _; exact hb
    | succ i _ =>
      intro h
      have h1 : (pairs a b i).2 ≠ 0 := h i (by omega)
      have h2 : (pairs a b i).1 % (pairs a b i).2 ≠ 0 := h (i + 1) le_rfl
      exact lt_of_le_of_ne (Int.emod_nonneg _ h1) h2.symm
  intro i h
  have hp := key i h
  refine ⟨?_, Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  show (pairs a b i).1 = (pairs a b i).1 / (pairs a b i).2 * (pairs a b i).2
    + (pairs a b i).1 % (pairs a b i).2
  rw [mul_comm]; exact (Int.mul_ediv_add_emod _ _).symm

/-- Step 2, the end: after at most `b` divisions a remainder is `0`. -/
theorem run_ends {a b : ℤ} (hb : 1 ≤ b) {q r : ℕ → ℤ} (h : Run a b q r) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℤ) ≤ b ∧ FirstZero r N := by
  have small : ∀ i : ℕ, (∀ j < i, r (j + 1) ≠ 0) → r (i + 1) ≤ b - i := by
    intro i
    induction i with
    | zero => intro _; simp [h.one]
    | succ i ih =>
      intro hi
      have h1 := ih fun j hj => hi j (by omega)
      have h2 := (h.step i fun j hj => hi j (by omega)).2.2
      push_cast
      show r (i + 2) ≤ _
      omega
  have ex : ∃ N : ℕ, (N : ℤ) ≤ b ∧ r (N + 1) = 0 := by
    by_contra hno
    push Not at hno
    have hB : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
    have h1 := small b.toNat fun j hj => hno j (by omega)
    have h3 := (h.step (b.toNat - 1) fun j hj => hno j (by omega)).2.1
    have h4 : b.toNat - 1 + 2 = b.toNat + 1 := by omega
    rw [h4] at h3
    exact hno b.toNat hB.le (by omega)
  classical
  refine ⟨Nat.find ex, ?_, (Nat.find_spec ex).1, (Nat.find_spec ex).2, fun j hj h0 => ?_⟩
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    have := (Nat.find_spec ex).2
    rw [h0, zero_add, h.one] at this
    omega
  · have := (Nat.find_spec ex).1
    exact Nat.find_min ex hj ⟨by omega, h0⟩

/-- Step 2, the chain `gcd (r 0, r 1) = gcd (r 1, r 2) = ⋯ = gcd (r N, 0) = r N`. -/
theorem run_gcd {a b : ℤ} (hb : 1 ≤ b) {q r : ℕ → ℤ} (h : Run a b q r) {N : ℕ}
    (hN : FirstZero r N) : IsGcd a b (r N) := by
  have chain : ∀ i ≤ N, ∀ d, IsGcd a b d ↔ IsGcd (r i) (r (i + 1)) d := by
    intro i
    induction i with
    | zero => intro _ d; rw [zero_add, h.zero, h.one]
    | succ i ih =>
      intro hi d
      rw [ih (by omega) d]
      exact IsGcd.congr (same_divisors (h.step i fun j hj => hN.2 j (by omega)).1)
  rw [chain N le_rfl, hN.1]
  apply isGcd_zero
  cases N with
  | zero => exact absurd hN.1 (by rw [zero_add, h.one]; omega)
  | succ M =>
    refine lt_of_le_of_ne ?_ (hN.2 M (by omega)).symm
    cases M with
    | zero => rw [zero_add, h.one]; omega
    | succ K => exact (h.step K fun j hj => hN.2 j (by omega)).2.1

/-- Step 3. Every remainder is a combination of `a` and `b`. -/
theorem run_combination {a b : ℤ} {q r : ℕ → ℤ} (h : Run a b q r) {N : ℕ}
    (hN : FirstZero r N) : ∀ i ≤ N, ∃ x y : ℤ, r i = a * x + b * y := by
  have two : ∀ i ≤ N, (∃ x y : ℤ, r i = a * x + b * y) ∧ ∃ x y : ℤ, r (i + 1) = a * x + b * y := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨⟨1, 0, by simp [h.zero]⟩, 0, 1, by simp [h.one]⟩
    | succ i ih =>
      intro hi
      obtain ⟨⟨x, y, h1⟩, x', y', h2⟩ := ih (by omega)
      refine ⟨⟨x', y', h2⟩, x - q (i + 1) * x', y - q (i + 1) * y', ?_⟩
      have h3 := (h.step i fun j hj => hN.2 j (by omega)).1
      show r (i + 2) = _
      calc r (i + 2) = r i - q (i + 1) * r (i + 1) := by rw [h3]; ring
        _ = _ := by rw [h1, h2]; ring
  exact fun i hi => (two i hi).1

/-- Step 4. For all integers there is a greatest common divisor, and it is a combination. -/
theorem exists_isGcd (a b : ℤ) : ∃ d x y : ℤ, IsGcd a b d ∧ a * x + b * y = d := by
  have sign : ∀ c : ℤ, ∃ e : ℤ, |c| = c * e := fun c => by
    rcases abs_choice c with h | h
    · exact ⟨1, by rw [h, mul_one]⟩
    · exact ⟨-1, by rw [h]; ring⟩
  have habs : ∀ t : ℤ, (t ∣ |a| ∧ t ∣ |b|) ↔ (t ∣ a ∧ t ∣ b) := fun t => by simp only [dvd_abs]
  obtain ⟨e, he⟩ := sign a
  obtain ⟨f, hf⟩ := sign b
  by_cases hb : b = 0
  · subst hb
    refine ⟨|a|, e, 0, ?_, by rw [he]; ring⟩
    by_cases ha : a = 0
    · exact .inl ⟨ha, rfl, by simp [ha]⟩
    · rw [← IsGcd.congr habs, abs_zero]
      exact isGcd_zero (abs_pos.mpr ha)
  · have hb1 : 1 ≤ |b| := Int.one_le_abs hb
    obtain ⟨q, r, h⟩ := exists_run (a := |a|) hb1
    obtain ⟨N, -, -, hN⟩ := run_ends hb1 h
    obtain ⟨x, y, hxy⟩ := run_combination h hN N le_rfl
    refine ⟨r N, e * x, f * y, (IsGcd.congr habs).mp (run_gcd hb1 h hN), ?_⟩
    rw [hxy, he, hf]; ring

theorem IsGcd.dvd {a b d : ℤ} (h : IsGcd a b d) : d ∣ a ∧ d ∣ b := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩
  · exact ⟨dvd_rfl, dvd_rfl⟩
  · exact h.1

theorem IsGcd.nonneg {a b d : ℤ} (h : IsGcd a b d) : 0 ≤ d := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, h⟩
  · exact le_rfl
  · exact zero_le_one.trans (h.2 ⟨one_dvd a, one_dvd b⟩)

theorem IsGcd.bezout {a b d : ℤ} (h : IsGcd a b d) : ∃ x y : ℤ, a * x + b * y = d := by
  obtain ⟨d', x, y, h', hxy⟩ := exists_isGcd a b
  exact ⟨x, y, hxy.trans (h'.unique h)⟩

/-- Step 5, second part. -/
theorem IsGcd.dvd_of_dvd {a b d : ℤ} (h : IsGcd a b d) {t : ℤ} (ha : t ∣ a) (hb : t ∣ b) :
    t ∣ d := by
  obtain ⟨x, y, hxy⟩ := h.bezout
  exact hxy ▸ dvd_add (ha.mul_right x) (hb.mul_right y)

/-- Step 5, first part. -/
theorem IsGcd.combinations {a b d : ℤ} (h : IsGcd a b d) (n : ℤ) :
    (∃ x y : ℤ, a * x + b * y = n) ↔ d ∣ n := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (h.dvd.1.mul_right x) (h.dvd.2.mul_right y)
  · rintro ⟨k, rfl⟩
    obtain ⟨x, y, hxy⟩ := h.bezout
    exact ⟨x * k, y * k, by rw [← hxy]; ring⟩

/-- Mathlib's `Int.gcd` is the greatest common divisor by size. -/
theorem isGcd_gcd (a b : ℤ) : IsGcd a b (Int.gcd a b) := by
  obtain ⟨d, _, _, h, -⟩ := exists_isGcd a b
  have h1 : d ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd h.dvd.1 h.dvd.2
  have h2 : (Int.gcd a b : ℤ) ∣ d := h.dvd_of_dvd (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  rwa [← Int.dvd_antisymm h.nonneg (Int.natCast_nonneg _) h1 h2]

theorem isGcd_iff {a b d : ℤ} : IsGcd a b d ↔ d = Int.gcd a b :=
  ⟨fun h => h.unique (isGcd_gcd a b), fun h => h ▸ isGcd_gcd a b⟩

/-- nt.division.euclid.proof. The four parts; `Int.gcd` is the greatest common divisor by size. -/
theorem euclid :
    (∀ a b : ℤ, IsGcd a b (Int.gcd a b)) ∧
    -- (a)
    (∀ a b q r : ℤ, a = q * b + r →
      (∀ t : ℤ, (t ∣ a ∧ t ∣ b) ↔ (t ∣ b ∧ t ∣ r)) ∧ Int.gcd a b = Int.gcd b r) ∧
    -- (b), with the combinations of Step 3
    (∀ a b : ℤ, 0 ≤ a → 1 ≤ b → (∃ q r : ℕ → ℤ, Run a b q r) ∧
      ∀ q r : ℕ → ℤ, Run a b q r →
        (∃ N : ℕ, 1 ≤ N ∧ (N : ℤ) ≤ b ∧ FirstZero r N) ∧
        ∀ N : ℕ, FirstZero r N → r N = Int.gcd a b ∧
          ∀ i ≤ N, ∃ x y : ℤ, r i = a * x + b * y) ∧
    -- (c)
    (∀ a b : ℤ, ∃ x y : ℤ, a * x + b * y = Int.gcd a b) ∧
    -- (d)
    (∀ a b : ℤ, (∀ n : ℤ, (∃ x y : ℤ, a * x + b * y = n) ↔ (Int.gcd a b : ℤ) ∣ n) ∧
      ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ (Int.gcd a b : ℤ)) := by
  refine ⟨isGcd_gcd, fun a b q r h => ⟨same_divisors h, ?_⟩, fun a b _ hb => ⟨exists_run hb,
    fun q r h => ⟨run_ends hb h, fun N hN => ⟨isGcd_iff.mp (run_gcd hb h hN),
      run_combination h hN⟩⟩⟩, fun a b => (isGcd_gcd a b).bezout,
    fun a b => ⟨(isGcd_gcd a b).combinations, fun t => (isGcd_gcd a b).dvd_of_dvd⟩⟩
  exact_mod_cast ((IsGcd.congr (same_divisors h)).mp (isGcd_gcd a b)).unique (isGcd_gcd b r)

/-! ### Exports -/

/-- Bézout's identity. -/
theorem bezout (a b : ℤ) : ∃ x y : ℤ, a * x + b * y = Int.gcd a b := (isGcd_gcd a b).bezout

/-- Bézout's identity for coprime integers. -/
theorem bezout_one {a b : ℤ} (h : Int.gcd a b = 1) : ∃ x y : ℤ, a * x + b * y = 1 := by
  simpa [h] using bezout a b

/-- The converse, which needs only that a common divisor divides each combination. -/
theorem coprime_of_combination {a b x y : ℤ} (h : a * x + b * y = 1) : Int.gcd a b = 1 := by
  have := ((isGcd_gcd a b).combinations 1).mp ⟨x, y, h⟩
  exact Nat.dvd_one.mp (by exact_mod_cast this)

/-! ### Euclid's lemma -/

/-- nt.division.coprime-divisor.proof, Step 1. -/
theorem dvd_of_coprime {d a b : ℤ} (h : Int.gcd d a = 1) (hd : d ∣ a * b) : d ∣ b := by
  obtain ⟨x, y, hxy⟩ := bezout_one h
  have hb : b = d * (x * b) + a * b * y := by linear_combination (-b) * hxy
  rw [hb]
  exact dvd_add (dvd_mul_right _ _) (hd.mul_right y)

/-- nt.division.coprime-divisor.proof, Step 2. -/
theorem mul_dvd_of_coprime {m n c : ℤ} (h : Int.gcd m n = 1) (hm : m ∣ c) (hn : n ∣ c) :
    m * n ∣ c := by
  obtain ⟨x, y, hxy⟩ := bezout_one h
  obtain ⟨k, hk⟩ := hm
  obtain ⟨l, hl⟩ := hn
  refine ⟨l * x + k * y, ?_⟩
  calc c = c * (m * x) + c * (n * y) := by linear_combination (-c) * hxy
    _ = (n * l) * (m * x) + (m * k) * (n * y) := by rw [← hl, ← hk]
    _ = _ := by ring

/-- A prime number that does not divide `a` is coprime to `a`. -/
theorem prime_coprime {p : ℕ} (hp : p.Prime) {a : ℤ} (h : ¬(p : ℤ) ∣ a) : Int.gcd p a = 1 := by
  have h1 : Int.gcd p a ∣ p := by exact_mod_cast (isGcd_gcd p a).dvd.1
  rcases (Nat.dvd_prime hp).mp h1 with h2 | h2
  · exact h2
  · exact absurd (h2 ▸ (isGcd_gcd p a).dvd.2) h

/-- nt.division.coprime-divisor.proof, Step 3. -/
theorem prime_dvd_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℤ, l ≠ [] → (p : ℤ) ∣ l.prod → ∃ a ∈ l, (p : ℤ) ∣ a
  | [], h, _ => absurd rfl h
  | [a], _, h => ⟨a, by simp, by simpa using h⟩
  | a :: b :: l, _, h => by
    by_cases ha : (p : ℤ) ∣ a
    · exact ⟨a, by simp, ha⟩
    · rw [List.prod_cons] at h
      obtain ⟨c, hc, hpc⟩ := prime_dvd_prod hp (b :: l) (by simp)
        (dvd_of_coprime (prime_coprime hp ha) h)
      exact ⟨c, List.mem_cons_of_mem a hc, hpc⟩

/-- nt.division.coprime-divisor.proof. The three parts, and the two counterexamples of the
statement without the hypothesis. -/
theorem coprime_divisor :
    (∀ d a b : ℤ, Int.gcd d a = 1 → d ∣ a * b → d ∣ b) ∧
    (∀ m n c : ℤ, Int.gcd m n = 1 → m ∣ c → n ∣ c → m * n ∣ c) ∧
    (∀ (p : ℕ), p.Prime → ∀ (k : ℕ) (a : Fin k → ℤ), 1 ≤ k → (p : ℤ) ∣ ∏ i, a i →
      ∃ i, (p : ℤ) ∣ a i) ∧
    ((4 : ℤ) ∣ 2 * 6 ∧ ¬(4 : ℤ) ∣ 2 ∧ ¬(4 : ℤ) ∣ 6) ∧
    ((4 : ℤ) ∣ 12 ∧ (6 : ℤ) ∣ 12 ∧ ¬(4 * 6 : ℤ) ∣ 12) := by
  refine ⟨fun _ _ _ => dvd_of_coprime, fun _ _ _ => mul_dvd_of_coprime, ?_, by decide, by decide⟩
  intro p hp k a hk h
  rw [← List.prod_ofFn] at h
  obtain ⟨c, hc, hpc⟩ := prime_dvd_prod hp _ (by
    rw [ne_eq, List.ofFn_eq_nil_iff]; omega) h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact ⟨i, hpc⟩

/-! ### The example 1071 and 462 -/

/-- The remainders `1071, 462, 147, 21, 0`. -/
def exR : ℕ → ℤ
  | 0 => 1071 | 1 => 462 | 2 => 147 | 3 => 21 | _ => 0

/-- The quotients `2, 3, 7`. -/
def exQ : ℕ → ℤ
  | 1 => 2 | 2 => 3 | 3 => 7 | _ => 0

/-- The three divisions are the run of Euclid's algorithm. -/
theorem example_run : Run 1071 462 exQ exR where
  zero := rfl
  one := rfl
  step
    | 0, _ => by simp [exQ, exR]
    | 1, _ => by simp [exQ, exR]
    | 2, _ => by simp [exQ, exR]
    | i + 3, h => absurd rfl (h 3 (by omega))

theorem example_first_zero : FirstZero exR 3 :=
  ⟨rfl, fun j hj => by interval_cases j <;> simp [exR]⟩

/-- nt.division.eg-euclid. The divisions, the way back, and the numbers that can be reached. Of the
picture: the squares have together the area of the rectangle, and `21` is the greatest integer that
divides both sides. -/
theorem example_1071_462 :
    -- the divisions
    ((1071 : ℤ) = 2 * 462 + 147 ∧ (462 : ℤ) = 3 * 147 + 21 ∧ (147 : ℤ) = 7 * 21 + 0) ∧
    Int.gcd 1071 462 = 21 ∧
    -- going back
    ((21 : ℤ) = 462 - 3 * 147 ∧ (147 : ℤ) = 1071 - 2 * 462 ∧
      (21 : ℤ) = 462 - 3 * (1071 - 2 * 462) ∧ (21 : ℤ) = 7 * 462 - 3 * 1071 ∧
      (3234 : ℤ) - 3213 = 21) ∧
    -- the picture
    ((1071 : ℤ) * 462 = 2 * 462 ^ 2 + 3 * 147 ^ 2 + 7 * 21 ^ 2 ∧
      IsGreatest {s : ℤ | s ∣ 1071 ∧ s ∣ 462} 21) ∧
    -- what can be reached
    (∀ n : ℤ, (∃ x y : ℤ, 1071 * x + 462 * y = n) ↔ 21 ∣ n) ∧
    (¬∃ x y : ℤ, 1071 * x + 462 * y = 100) ∧ (1071 * (-6) + 462 * 14 = (42 : ℤ)) := by
  have h : IsGcd 1071 462 21 := run_gcd (by norm_num) example_run example_first_zero
  refine ⟨by norm_num, by exact_mod_cast (isGcd_iff.mp h).symm, by norm_num, ⟨by norm_num, ?_⟩,
    h.combinations, ?_, by norm_num⟩
  · rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · norm_num at h
    · exact h
  · rw [h.combinations]; decide

end Arche.Lessons.First.W8Division.Euclid
