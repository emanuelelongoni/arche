import Arche.Drills.Items.ThreeWays
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false

namespace Arche.Drills.Items.TwoHalves

/-!
Certificates for the drills of `library/drills/dev.ring.factors.pid-unique.two-halves.yaml`.
-/

/-! ### Generators, and what fails without them -/

/-- `S` is an ideal of the whole numbers, and `g₀` is the only number `g ≥ 0` such that `S` consists of
the multiples of `g`. -/
def OnlyGenerator (S : Set ℤ) (g₀ : ℤ) : Prop :=
  (∃ I : Ideal ℤ, (I : Set ℤ) = S) ∧ ∀ g : ℤ, 0 ≤ g → (S = {n | g ∣ n} ↔ g = g₀)

theorem onlyGenerator {S : Set ℤ} {g₀ : ℤ} (h0 : 0 ≤ g₀) (h : ∀ n, n ∈ S ↔ g₀ ∣ n) :
    OnlyGenerator S g₀ := by
  have hS : S = {n | g₀ ∣ n} := Set.ext h
  refine ⟨⟨Ideal.span {g₀}, ?_⟩, fun g hg => ⟨fun e => ?_, fun e => e ▸ hS⟩⟩
  · ext n
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, h]
  · have h1 (n : ℤ) : g ∣ n ↔ g₀ ∣ n := by rw [← h, e]; rfl
    exact Int.dvd_antisymm hg h0 ((h1 g₀).mpr dvd_rfl) ((h1 g).mp dvd_rfl)

/-- `find-generator`: the four sets are ideals of the whole numbers, and their only generators `g ≥ 0`
are `6`, `1`, `12` and `0`. The last part has the two equations of the explanation. -/
theorem find_generator :
    OnlyGenerator {n | ∃ x y : ℤ, n = 12 * x + 18 * y} 6 ∧
    OnlyGenerator {n | ∃ x y z : ℤ, n = 4 * x + 6 * y + 9 * z} 1 ∧
    OnlyGenerator {n | 4 ∣ n ∧ 6 ∣ n} 12 ∧
    OnlyGenerator {0} 0 ∧
    ((6 : ℤ) = 18 - 12 ∧ (1 : ℤ) = 9 - 4 * 2) := by
  refine ⟨onlyGenerator (by norm_num) fun n => ⟨?_, ?_⟩,
    onlyGenerator (by norm_num) fun n => ⟨fun _ => one_dvd n, fun _ => ⟨-2 * n, 0, n, by ring⟩⟩,
    onlyGenerator (by norm_num) fun n => ?_, onlyGenerator le_rfl fun n => ?_, by norm_num⟩
  · rintro ⟨x, y, rfl⟩
    omega
  · rintro ⟨k, rfl⟩
    exact ⟨-k, k, by ring⟩
  · change 4 ∣ n ∧ 6 ∣ n ↔ _
    omega
  · rw [Set.mem_singleton_iff, zero_dvd_iff]

section Splitting

variable {R : Type*} [CommRing R]

/-- `z` cannot be split into two numbers that both have no inverse. -/
def Unsplit (z : R) : Prop := ∀ x y, z = x * y → IsUnit x ∨ IsUnit y

/-- Splitting `z` need never stop: `z` is split into two numbers without inverse, one of the two is
split again in this way, and so on for ever. -/
def Endless (z : R) : Prop :=
  ∃ a : ℕ → R, a 0 = z ∧ ∀ n, ∃ b, a n = a (n + 1) * b ∧ ¬ IsUnit (a (n + 1)) ∧ ¬ IsUnit b

end Splitting

open Arche.Drills.Items.ThreeWays in
theorem unit_iff (x : ℤ√(-5)) : IsUnit x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    exact norm_one ((Zsqrtd.norm_eq_one_iff' (by norm_num) x).mpr h)
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

theorem norm_pos {x : ℤ√(-5)} (h : x ≠ 0) : 0 < x.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by norm_num) x)
    fun e => h ((Zsqrtd.norm_eq_zero_iff (by norm_num) x).mp e.symm)

/-- Both parts of a splitting have a smaller size. -/
theorem norm_lt {x y : ℤ√(-5)} (h : x * y ≠ 0) (hy : ¬ IsUnit y) : x.norm < (x * y).norm := by
  have hx := norm_pos (left_ne_zero_of_mul h)
  have h1 := norm_pos (right_ne_zero_of_mul h)
  have h2 : y.norm ≠ 1 := fun e => hy ((Zsqrtd.norm_eq_one_iff' (by norm_num) y).mp e)
  rw [Zsqrtd.norm_mul]
  nlinarith [show 2 ≤ y.norm by omega]

theorem not_endless {z : ℤ√(-5)} (hz : z ≠ 0) : ¬ Endless z := by
  rintro ⟨a, h0, h⟩
  have h1 (n : ℕ) : a n ≠ 0 ∧ (a n).norm + n ≤ z.norm := by
    induction n with
    | zero => rw [h0]; simpa using hz
    | succ n ih =>
      obtain ⟨b, e, -, hb⟩ := h n
      have h2 := ih.1
      rw [e] at h2
      have h3 := norm_lt h2 hb
      rw [← e] at h3
      exact ⟨left_ne_zero_of_mul h2, by push_cast; omega⟩
  have h2 := h1 (z.norm.toNat + 1)
  have h3 := norm_pos h2.1
  have h4 := h2.2
  push_cast at h4
  omega

theorem unsplit_three : Unsplit (3 : ℤ√(-5)) := by
  intro x y h
  have hm := congrArg Zsqrtd.norm h
  rw [Zsqrtd.norm_mul, show (3 : ℤ√(-5)).norm = 9 by decide] at hm
  have hx : 0 ≤ x.norm := Zsqrtd.norm_nonneg (by norm_num) x
  have hy : 0 ≤ y.norm := Zsqrtd.norm_nonneg (by norm_num) y
  have nx := ThreeWays.norm_ne x
  have ny := ThreeWays.norm_ne y
  rw [← Zsqrtd.norm_eq_one_iff' (by norm_num), ← Zsqrtd.norm_eq_one_iff' (by norm_num)]
  by_contra! h1
  have x0 : x.norm ≠ 0 := fun h => by rw [h, zero_mul] at hm; omega
  have y0 : y.norm ≠ 0 := fun h => by rw [h, mul_zero] at hm; omega
  have := mul_le_mul (show 4 ≤ x.norm by omega) (show 4 ≤ y.norm by omega) (by norm_num) hx
  omega

/-- `which-half-fails`: in the ring of the numbers `a + b√-5`, written `⟨a, b⟩`, splitting a number
other than `0` always stops, but `2` cannot be split and divides the product `(1 + √-5)(1 - √-5)` and
neither factor. So the second statement is true, and the first and the third are false. The number `0`
has to be left out: `0 = 0 · 2` can be split again and again. The other parts are what the question and
the explanation say: `6 = 2 · 3 = (1 + √-5)(1 - √-5)`, none of the four factors can be split, the size
`a² + 5b²` of a product is the product of the sizes, it is `1` only for `1` and `-1`, these are the
numbers with an inverse, both parts of a splitting have a smaller size, and `2` is not prime. -/
theorem which_half_fails :
    -- the three statements, for numbers other than `0`
    (¬ ∃ z : ℤ√(-5), z ≠ 0 ∧ Endless z) ∧
    ((∀ z : ℤ√(-5), z ≠ 0 → ¬ Endless z) ∧
      ∃ p x y : ℤ√(-5), Unsplit p ∧ p ∣ x * y ∧ ¬ p ∣ x ∧ ¬ p ∣ y) ∧
    (¬ ((∀ z : ℤ√(-5), z ≠ 0 → ¬ Endless z) ∧
      ∀ p x y : ℤ√(-5), Unsplit p → p ∣ x * y → p ∣ x ∨ p ∣ y)) ∧
    -- the number `0`
    Endless (0 : ℤ√(-5)) ∧
    -- the question
    ((⟨0, 1⟩ : ℤ√(-5)) ^ 2 = -5 ∧ ∀ a b : ℤ, (⟨a, b⟩ : ℤ√(-5)) = a + b * ⟨0, 1⟩) ∧
    ((6 : ℤ√(-5)) = 2 * 3 ∧ (6 : ℤ√(-5)) = ⟨1, 1⟩ * ⟨1, -1⟩) ∧
    (Unsplit (2 : ℤ√(-5)) ∧ Unsplit (3 : ℤ√(-5)) ∧ Unsplit (⟨1, 1⟩ : ℤ√(-5)) ∧
      Unsplit (⟨1, -1⟩ : ℤ√(-5))) ∧
    ((∀ x : ℤ√(-5), x.norm = x.re ^ 2 + 5 * x.im ^ 2) ∧
      (∀ x y : ℤ√(-5), (x * y).norm = x.norm * y.norm) ∧
      (∀ x : ℤ√(-5), x.norm = 1 ↔ x = 1 ∨ x = -1) ∧ ∀ x : ℤ√(-5), IsUnit x ↔ x = 1 ∨ x = -1) ∧
    -- the explanation
    (∀ x y : ℤ√(-5), x * y ≠ 0 → ¬ IsUnit x → ¬ IsUnit y →
      x.norm < (x * y).norm ∧ y.norm < (x * y).norm) ∧
    ((2 : ℤ√(-5)) ∣ 6 ∧ ¬ (2 : ℤ√(-5)) ∣ ⟨1, 1⟩ ∧ ¬ (2 : ℤ√(-5)) ∣ ⟨1, -1⟩ ∧
      Irreducible (2 : ℤ√(-5)) ∧ ¬ Prime (2 : ℤ√(-5))) := by
  obtain ⟨h1, h2, ⟨-, d, nd, np, -⟩, ⟨i2, -⟩, h3, h4, -, -, h5⟩ := ThreeWays.two_among_others
  rw [not_or] at nd
  have un {z : ℤ√(-5)} (h : z.norm = 4 ∨ z.norm = 6) : Unsplit z := fun x y e => by
    rw [unit_iff, unit_iff]
    exact ThreeWays.split h e
  have u2 : Unsplit (2 : ℤ√(-5)) := un (Or.inl (by decide))
  have stop : ∀ z : ℤ√(-5), z ≠ 0 → ¬ Endless z := fun _ => not_endless
  refine ⟨fun ⟨z, hz, e⟩ => stop z hz e, ⟨stop, 2, _, _, u2, d, nd.1, nd.2⟩,
    fun h => (h.2 2 _ _ u2 d).elim nd.1 nd.2, ⟨fun _ => 0, rfl, fun _ => ⟨2, by simp, by simp,
      i2.not_isUnit⟩⟩, h1, ⟨h2.1.symm, h2.2.symm⟩,
    ⟨u2, unsplit_three, un (Or.inr (by decide)), un (Or.inr (by decide))⟩,
    ⟨h3, h4, h5, unit_iff⟩, fun x y h hx hy => ⟨norm_lt h hy, ?_⟩, ⟨3, h2.1.symm⟩, nd.1, nd.2, i2, np⟩
  rw [mul_comm] at h ⊢
  exact norm_lt h hx

section Polynomials

open Polynomial

/-- The ideal of all polynomials with integer coefficients whose constant coefficient is even. -/
noncomputable def evenConst : Ideal ℤ[X] := (Ideal.span {(2 : ℤ)}).comap (evalRingHom 0)

theorem mem_evenConst (f : ℤ[X]) : f ∈ evenConst ↔ Even (f.eval 0) := by
  rw [evenConst, Ideal.mem_comap, Ideal.mem_span_singleton, even_iff_two_dvd]
  rfl

theorem dvd_two {g : ℤ[X]} (h : g ∣ 2) : g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2 := by
  have h2 : g ∣ C 2 := by simpa using h
  have hd : g.natDegree = 0 := by
    have := natDegree_le_of_dvd h2 (C_ne_zero.mpr two_ne_zero)
    rwa [natDegree_C, Nat.le_zero] at this
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd
  rw [C_dvd_iff_dvd_coeff] at h2
  have ha : a ∣ 2 := by simpa using h2 0
  have h3 := Int.le_of_dvd two_pos ha
  have h4 := Int.le_of_dvd two_pos (neg_dvd.mpr ha)
  have h5 : a ≠ 0 := by rintro rfl; simp at ha
  have h6 : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by omega
  rcases h6 with rfl | rfl | rfl | rfl <;> simp

theorem not_two_dvd_X : ¬ (2 : ℤ[X]) ∣ X := by
  intro h
  have h2 : C (2 : ℤ) ∣ X := by simpa using h
  have := (C_dvd_iff_dvd_coeff _ _).mp h2 1
  rw [coeff_X_one] at this
  omega

theorem dvd_two_X {g : ℤ[X]} (h : g ∣ 2) (hX : g ∣ X) : g = 1 ∨ g = -1 := by
  rcases dvd_two h with h | h | rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
  · exact (not_two_dvd_X hX).elim
  · exact (not_two_dvd_X (neg_dvd.mp hX)).elim

/-- `no-single-generator`: the polynomials with integer coefficients and an even constant coefficient
form an ideal `I`. The first three statements are true: `2` and `X` lie in `I`, a generator `g` would
divide both, and exactly `1` and `-1` divide both. The last two are false: `1` is not in `I`, and `I`
does not consist of the multiples of one polynomial. The last part has the steps of the explanation: only
`±1` and `±2` divide `2`, and `±2` do not divide `X`. -/
theorem no_single_generator :
    (∀ f : ℤ[X], f ∈ evenConst ↔ Even (f.eval 0)) ∧ (∀ f : ℤ[X], f.eval 0 = f.coeff 0) ∧
    ((2 : ℤ[X]) ∈ evenConst ∧ X ∈ evenConst) ∧
    (∀ g : ℤ[X], (∀ f, f ∈ evenConst ↔ g ∣ f) → g ∣ 2 ∧ g ∣ X) ∧
    (∀ g : ℤ[X], g ∣ 2 ∧ g ∣ X ↔ g = 1 ∨ g = -1) ∧
    (1 : ℤ[X]) ∉ evenConst ∧
    (¬ ∃ g : ℤ[X], ∀ f, f ∈ evenConst ↔ g ∣ f) ∧
    ((∀ g : ℤ[X], g ∣ 2 → g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2) ∧ ¬ (2 : ℤ[X]) ∣ X ∧
      ¬ (-2 : ℤ[X]) ∣ X) := by
  have m2 : (2 : ℤ[X]) ∈ evenConst := by
    rw [mem_evenConst]
    simp
  have mX : (X : ℤ[X]) ∈ evenConst := by
    rw [mem_evenConst]
    simp
  have m1 : (1 : ℤ[X]) ∉ evenConst := by
    rw [mem_evenConst]
    simp
  refine ⟨mem_evenConst, fun f => (coeff_zero_eq_eval_zero f).symm, ⟨m2, mX⟩,
    fun g h => ⟨(h 2).mp m2, (h X).mp mX⟩, fun g => ⟨fun h => dvd_two_X h.1 h.2, ?_⟩, m1, ?_,
    fun g => dvd_two, not_two_dvd_X, fun h => not_two_dvd_X (neg_dvd.mp h)⟩
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, one_dvd _⟩
    · exact ⟨neg_dvd.mpr (one_dvd _), neg_dvd.mpr (one_dvd _)⟩
  · rintro ⟨g, h⟩
    refine m1 ((h 1).mpr ?_)
    rcases dvd_two_X ((h 2).mp m2) ((h X).mp mX) with rfl | rfl
    · exact dvd_rfl
    · exact neg_dvd.mpr dvd_rfl

end Polynomials

/-! ### What the generator gives -/

/-- `multiply-by-b`: for whole numbers `r` and `s` with `1 ≤ r ≤ 5` the equation `b = 7(rb + sc)` holds
for all whole numbers `b` and `c` with `5b = 7c` exactly if `r = 3` and `s = -4`. For such `b` and `c` the
number `7` divides `b`. The last part has the equations of the explanation. -/
theorem multiply_by_b :
    (∀ b c : ℤ, 5 * b = 7 * c → 7 ∣ b) ∧
    (∀ r s : ℤ, 1 ≤ r → r ≤ 5 →
      ((∀ b c : ℤ, 5 * b = 7 * c → b = 7 * (r * b + s * c)) ↔ r = 3 ∧ s = -4)) ∧
    ((1 : ℤ) = 7 * 3 + 5 * (-4) ∧ ∀ b c : ℤ, b = 7 * (3 * b) - 4 * (5 * b) ∧
      (5 * b = 7 * c → 7 * (3 * b) - 4 * (5 * b) = 7 * (3 * b) - 4 * (7 * c) ∧
        7 * (3 * b) - 4 * (7 * c) = 7 * (3 * b - 4 * c))) := by
  refine ⟨fun b c h => by omega, fun r s h1 h5 => ⟨fun h => ?_, ?_⟩, by norm_num,
    fun b c => ⟨by ring, fun h => ⟨by rw [h], by ring⟩⟩⟩
  · have := h 7 5 (by norm_num)
    omega
  · rintro ⟨rfl, rfl⟩ b c h
    linarith

/-- There is a staircase of ideals of the whole numbers with `n` steps from the multiples of `a` to the
whole ring: `(a) = I 0 ⊂ I 1 ⊂ ⋯ ⊂ I n = (1)`, where each ideal is really larger than the one before. -/
def Staircase (a n : ℕ) : Prop :=
  ∃ I : Fin (n + 1) → Ideal ℤ, (∀ i : Fin n, I i.castSucc < I i.succ) ∧
    I 0 = Ideal.span {(a : ℤ)} ∧ I (Fin.last n) = Ideal.span {1}

open ArithmeticFunction in
/-- A smaller divisor has fewer prime factors. -/
theorem factors_lt {a b : ℕ} (ha : a ≠ 0) (h : Ideal.span {(a : ℤ)} < Ideal.span {(b : ℤ)}) :
    b ≠ 0 ∧ cardFactors b < cardFactors a := by
  rw [lt_iff_le_not_ge, Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton, Int.natCast_dvd_natCast, Int.natCast_dvd_natCast] at h
  obtain ⟨⟨c, rfl⟩, h2⟩ := h
  have hb := left_ne_zero_of_mul ha
  have hc := right_ne_zero_of_mul ha
  refine ⟨hb, ?_⟩
  rw [cardFactors_mul hb hc]
  have : cardFactors c ≠ 0 := fun e => by
    rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp e with rfl | rfl
    · exact hc rfl
    · exact h2 (by simp)
  omega

open ArithmeticFunction in
theorem staircase_le {n : ℕ} : ∀ {a : ℕ}, a ≠ 0 → Staircase a n → n ≤ cardFactors a := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    rintro a ha ⟨I, h, h0, h1⟩
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I 1)).principal
    have hg' : I 1 = Ideal.span {(g.natAbs : ℤ)} := by
      rw [hg, Int.span_natAbs]
    have h2 := h 0
    rw [Fin.castSucc_zero, h0, Fin.succ_zero_eq_one, hg'] at h2
    obtain ⟨hb, hlt⟩ := factors_lt ha h2
    have h3 := ih hb ⟨fun i => I i.succ, fun i => h i.succ, hg', h1⟩
    omega

open ArithmeticFunction in
theorem staircase_exists (a : ℕ) (ha : a ≠ 0) : Staircase a (cardFactors a) := by
  induction a using induction_on_primes with
  | zero => exact (ha rfl).elim
  | one =>
    rw [cardFactors_one]
    exact ⟨fun _ => Ideal.span {1}, fun i => i.elim0, by simp, rfl⟩
  | prime_mul p m hp ih =>
    have hm := right_ne_zero_of_mul ha
    obtain ⟨I, h, h0, h1⟩ := ih hm
    rw [cardFactors_mul hp.ne_zero hm, cardFactors_apply_prime hp, add_comm]
    refine ⟨Fin.cons (Ideal.span {((p * m : ℕ) : ℤ)}) I, fun i => ?_, rfl, h1⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0, lt_iff_le_not_ge,
        Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton,
        Int.natCast_dvd_natCast, Int.natCast_dvd_natCast]
      refine ⟨Dvd.intro_left p rfl, fun h2 => ?_⟩
      have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h2
      nlinarith [hp.two_le, Nat.pos_of_ne_zero hm]
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact h j

open ArithmeticFunction in
/-- `longest-staircase`: for a whole number `a ≥ 2` the largest number of steps of a staircase of ideals
from `(a)` to `(1)` is the number of prime factors of `a`, each counted as often as it occurs. For `72`,
`32`, `30` and `7` this gives `5`, `5`, `3` and `1`. The last part has the factorisations of the
explanation. -/
theorem longest_staircase :
    (∀ a : ℕ, 2 ≤ a → IsGreatest {n | Staircase a n} a.primeFactorsList.length) ∧
    IsGreatest {n | Staircase 72 n} 5 ∧ IsGreatest {n | Staircase 32 n} 5 ∧
    IsGreatest {n | Staircase 30 n} 3 ∧ IsGreatest {n | Staircase 7 n} 1 ∧
    (72 = 2 * 2 * 2 * 3 * 3 ∧ 32 = 2 ^ 5 ∧ 30 = 2 * 3 * 5 ∧ Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
      Nat.Prime 7) := by
  have key (a : ℕ) (h : a ≠ 0) : IsGreatest {n | Staircase a n} (cardFactors a) :=
    ⟨staircase_exists a h, fun n hn => staircase_le h hn⟩
  have p2 : cardFactors 2 = 1 := cardFactors_apply_prime Nat.prime_two
  have p3 : cardFactors 3 = 1 := cardFactors_apply_prime Nat.prime_three
  have p5 : cardFactors 5 = 1 := cardFactors_apply_prime Nat.prime_five
  have h72 : cardFactors 72 = 5 := by
    rw [show 72 = 2 * 2 * 2 * 3 * 3 by norm_num]
    repeat rw [cardFactors_mul (by norm_num) (by norm_num)]
    rw [p2, p3]
  have h32 : cardFactors 32 = 5 := by
    rw [show 32 = 2 ^ 5 by norm_num, cardFactors_apply_prime_pow Nat.prime_two]
  have h30 : cardFactors 30 = 3 := by
    rw [show 30 = 2 * 3 * 5 by norm_num]
    repeat rw [cardFactors_mul (by norm_num) (by norm_num)]
    rw [p2, p3, p5]
  have h7 : cardFactors 7 = 1 := cardFactors_apply_prime (by norm_num)
  exact ⟨fun a ha => key a (by omega), h72 ▸ key 72 (by norm_num), h32 ▸ key 32 (by norm_num),
    h30 ▸ key 30 (by norm_num), h7 ▸ key 7 (by norm_num), by norm_num⟩

section Circle

open Arche.Lessons.Next.N1Circle LaurentPolynomial

/-- `A` is the ring of all sums `∑ cₖ uᵏ` with `u = e^{it}`, as functions of the real number `t`: an
element of `A` is determined by its values, and the functions that occur are exactly these sums. -/
def IsCircleRing : Prop :=
  Function.Injective (fun (f : A) (t : ℝ) => val t f) ∧
    (∀ t : ℝ, val t u = Complex.exp (t * Complex.I)) ∧
    ∀ φ : ℝ → ℂ, (∃ f : A, ∀ t, φ t = val t f) ↔ ∃ (n : ℕ) (c : ℤ → ℂ),
      ∀ t : ℝ, φ t = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k

theorem isCircleRing : IsCircleRing :=
  ⟨Degree.ring.1, fun t => by simp [val_T], Degree.ring.2.1⟩

/-- `f` is `(u - 1)(u + 1)` times an element with an inverse. -/
def Same (f : A) : Prop := ∃ w : A, IsUnit w ∧ f = (u - 1) * (u + 1) * w

/-- An element with an inverse has no zero. So a function that is `(u - 1)(u + 1)` times such an element
is `0` exactly for the values `1` and `-1` of `u`. -/
theorem Same.zero {f : A} (h : Same f) {a : ℂ} (ha : a ≠ 0) :
    ev a ha f = 0 ↔ a = 1 ∨ a = -1 := by
  obtain ⟨w, hw, rfl⟩ := h
  have h1 := (hw.map (ev a ha)).ne_zero
  simp [h1, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- `same-up-to-units`: `sin t`, `1 - u⁻²` and `5u³(u² - 1)` are `(u - 1)(u + 1)` times an element with an
inverse, and `cos t`, `u² + 1` and `sin 2t` are not. `A` is the ring of the drill, `T k` is `uᵏ`, `C c` is
the constant `c`, and `ev a` is the value for `u = a`. The other parts are what the question and the
explanation say: which elements have an inverse, the formulas for `sin t` and `cos t`, and the values. -/
theorem same_up_to_units :
    IsCircleRing ∧
    (∀ t : ℝ, val t (sin 1) = Real.sin t ∧ val t (cos 1) = Real.cos t ∧
      val t (sin 2) = Real.sin (2 * t)) ∧
    (Same (sin 1) ∧ ¬ Same (cos 1) ∧ Same (1 - T (-2)) ∧ ¬ Same (u ^ 2 + 1) ∧
      Same (5 * u ^ 3 * (u ^ 2 - 1)) ∧ ¬ Same (sin 2)) ∧
    ((∀ c : ℂ, c ≠ 0 → IsUnit (C c : A)) ∧ (∀ k : ℤ, IsUnit (T k : A)) ∧
      ∀ (w : A), IsUnit w → ∀ (a : ℂ) (ha : a ≠ 0), ev a ha w ≠ 0) ∧
    ((sin 1 : A) = C (1 / (2 * Complex.I)) * (u - T (-1)) ∧
      (sin 1 : A) = C (1 / (2 * Complex.I)) * T (-1) * (u ^ 2 - 1) ∧
      (1 - T (-2) : A) = T (-2) * (u ^ 2 - 1) ∧
      (cos 1 : A) = C (1 / 2) * T (-1) * (u ^ 2 + 1) ∧
      (sin 2 : A) = 2 * (sin 1 : A) * (cos 1 : A)) ∧
    (ev 1 one_ne_zero (cos 1) = 1 ∧ ev 1 one_ne_zero (u ^ 2 + 1) = 2 ∧
      ev Complex.I Complex.I_ne_zero (sin 2) = 0 ∧
      ev Complex.I Complex.I_ne_zero ((u - 1) * (u + 1)) ≠ 0) := by
  have uC {c : ℂ} (h : c ≠ 0) : IsUnit (C c : A) := (isUnit_iff_ne_zero.mpr h).map C
  have t1 : (T (-1) : A) * u = 1 := by rw [← T_add]; simp
  have t2 : (T (-2) : A) * u ^ 2 = 1 := by rw [T_pow, ← T_add]; simp
  have s1 : (sin 1 : A) = C (1 / (2 * Complex.I)) * (u - T (-1)) := sin_coe 1
  have s2 : (sin 1 : A) = C (1 / (2 * Complex.I)) * T (-1) * (u ^ 2 - 1) := by
    rw [s1]
    linear_combination -(C (1 / (2 * Complex.I)) * u : A) * t1
  have s3 : (1 - T (-2) : A) = T (-2) * (u ^ 2 - 1) := by linear_combination -t2
  have s4 : (cos 1 : A) = C (1 / 2) * T (-1) * (u ^ 2 + 1) := by
    rw [cos_coe]
    linear_combination -(C (1 / 2) * u : A) * t1
  have s5 : (sin 2 : A) = 2 * (sin 1 : A) * (cos 1 : A) := by
    rw [Degree.sin_two]
    rfl
  have v1 : ev 1 one_ne_zero (cos 1) = 1 := by
    rw [cos_coe]
    simp
    norm_num
  have v2 : ev 1 one_ne_zero (u ^ 2 + 1) = 2 := by
    simp
    norm_num
  have v3 : ev Complex.I Complex.I_ne_zero (sin 2) = 0 := by
    rw [s5, s4]
    simp
  have hI : ¬ (Complex.I = 1 ∨ Complex.I = -1) := by
    rintro (h | h) <;> simpa using congrArg Complex.im h
  refine ⟨isCircleRing, fun t => ⟨by simp, by simp, by simp⟩,
    ⟨⟨C (1 / (2 * Complex.I)) * T (-1), (uC (by simp)).mul (isUnit_T _), by rw [s2]; ring⟩,
      fun h => ?_, ⟨T (-2), isUnit_T _, by rw [s3]; ring⟩, fun h => ?_,
      ⟨C 5 * T 3, (uC (by norm_num)).mul (isUnit_T _), ?_⟩, fun h => hI ((h.zero _).mp v3)⟩,
    ⟨fun _ => uC, isUnit_T, fun w hw a ha => (hw.map (ev a ha)).ne_zero⟩, ⟨s1, s2, s3, s4, s5⟩,
    v1, v2, v3, ?_⟩
  · rw [(h.zero one_ne_zero).mpr (Or.inl rfl)] at v1
    exact zero_ne_one v1
  · rw [(h.zero one_ne_zero).mpr (Or.inl rfl)] at v2
    exact two_ne_zero v2.symm
  · rw [show (T 3 : A) = u ^ 3 by rw [T_pow]; simp, show (C 5 : A) = 5 from map_ofNat C 5]
    ring
  · have : Same ((u - 1) * (u + 1)) := ⟨1, isUnit_one, by ring⟩
    exact fun h => hI ((this.zero _).mp h)

end Circle

end Arche.Drills.Items.TwoHalves
