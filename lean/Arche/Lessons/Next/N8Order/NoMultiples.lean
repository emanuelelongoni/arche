import Arche.Lessons.GroebnerBases.DicksonSequences
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Never name a multiple

Two players name positive whole numbers in turn, and no number may be a multiple of a number that
was named before. The move number `n` is `x n`, and the first move is `x 0`.
-/

namespace Arche.Lessons.Next.N8Order.NoMultiples

/-- After the numbers in `H` have been named, `n` may be named: it is a positive whole number and
no multiple of a number in `H`. -/
def Allowed (H : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ ∀ m ∈ H, ¬ m ∣ n

/-- The set of the numbers named in the first `n` moves. -/
def named (x : ℕ → ℕ) (n : ℕ) : Set ℕ := x '' Set.Iio n

/-- The first `L` moves of `x` keep the rule, and all numbers named lie in `A`. -/
def Legal (A : Set ℕ) (x : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ n < L, x n ∈ A ∧ Allowed (named x n) (x n)

/-- The numbers `2^a 3^b`. -/
def TwoThree : Set ℕ := {n | ∃ a b, n = 2 ^ a * 3 ^ b}

theorem named_succ (x : ℕ → ℕ) (n : ℕ) : named x (n + 1) = insert (x n) (named x n) := by
  ext m
  simp only [named, Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨k, hk | rfl, rfl⟩
    · exact Or.inr ⟨k, hk, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨n, Or.inr rfl, rfl⟩
    · exact ⟨k, Or.inl hk, rfl⟩

theorem allowed_insert {H : Set ℕ} {m n : ℕ} :
    Allowed (insert m H) n ↔ Allowed H n ∧ ¬ m ∣ n := by
  simp only [Allowed, Set.forall_mem_insert]
  tauto

/-- Nothing can be named after `1`. -/
theorem nothing_after_one {H : Set ℕ} (h : 1 ∈ H) (n : ℕ) : ¬ Allowed H n :=
  fun hn => hn.2 1 h (one_dvd n)

/-- As long as `1` has not been named, it can be named. -/
theorem one_allowed {H : Set ℕ} (h : 1 ∉ H) : Allowed H 1 :=
  ⟨one_pos, fun _ hm hd => h (Nat.dvd_one.mp hd ▸ hm)⟩

/-- `2^a 3^b` divides `2^c 3^d` if and only if `a ≤ c` and `b ≤ d`. -/
theorem dvd_iff {a b c d : ℕ} : 2 ^ a * 3 ^ b ∣ 2 ^ c * 3 ^ d ↔ a ≤ c ∧ b ≤ d := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => mul_dvd_mul (pow_dvd_pow 2 h.1) (pow_dvd_pow 3 h.2)⟩
  · have h1 : 2 ^ a ∣ 2 ^ c := Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.pow a d (by norm_num)) ((Dvd.intro _ rfl).trans h)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h1
  · have h1 : 3 ^ b ∣ 3 ^ d := Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow b c (by norm_num)) ((Dvd.intro_left _ rfl).trans h)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h1

/-- The prime numbers in turn: a game that never ends. -/
theorem primes_for_ever (L : ℕ) : Legal {n | n.Prime} (Nat.nth Nat.Prime) L := by
  intro n _
  have hp := fun k => Nat.prime_nth_prime k
  refine ⟨hp n, (hp n).pos, ?_⟩
  rintro _ ⟨k, hk, rfl⟩ hd
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime hk).ne
    ((Nat.prime_dvd_prime_iff_eq (hp k) (hp n)).mp hd)

/-- With the numbers `2^a 3^b` no game goes on for ever. -/
theorem must_end (x : ℕ → ℕ) : ¬ ∀ L, Legal TwoThree x L := by
  intro h
  -- the pairs of exponents of all numbers named, and Dickson's lemma
  let M : Set (Fin 2 → ℕ) := {e | ∃ n, x n = 2 ^ e 0 * 3 ^ e 1}
  obtain ⟨F, hFM, hF, hcover⟩ := GroebnerBases.DicksonSequences.certify M
  have hplace : ∀ e : Fin 2 → ℕ, ∃ n, e ∈ F → x n = 2 ^ e 0 * 3 ^ e 1 := fun e => by
    by_cases he : e ∈ F
    · obtain ⟨n, hn⟩ := hFM he
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose place hplace using hplace
  -- the move number `b + 1` comes after all numbers of `F` have been named
  obtain ⟨b, hb⟩ := (hF.image place).bddAbove
  obtain ⟨⟨c, d, hcd⟩, -, hno⟩ := h (b + 2) (b + 1) (by omega)
  obtain ⟨e, heF, hle⟩ := hcover ![c, d] ⟨b + 1, by simpa using hcd⟩
  refine hno (x (place e)) ⟨_, Nat.lt_succ_of_le (hb ⟨e, heF, rfl⟩), rfl⟩ ?_
  rw [hplace e heF, hcd]
  exact dvd_iff.mpr ⟨hle 0, hle 1⟩

/-- After the first number `6` only powers of `2` and powers of `3` remain. -/
theorem after_six (n : ℕ) :
    (n ∈ TwoThree ∧ Allowed {6} n) ↔ (∃ a, n = 2 ^ a) ∨ ∃ b, n = 3 ^ b := by
  have h6 : 6 = 2 ^ 1 * 3 ^ 1 := by norm_num
  constructor
  · rintro ⟨⟨a, b, rfl⟩, -, h⟩
    have h := h 6 rfl
    rw [h6, dvd_iff] at h
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Or.inl ⟨a, by simp⟩
    · obtain rfl : a = 0 := by omega
      exact Or.inr ⟨b, by simp⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨⟨a, 0, by simp⟩, by positivity, ?_⟩
      rintro _ rfl hd
      have := (dvd_iff (a := 1) (b := 1) (c := a) (d := 0)).mp (by simpa using hd)
      omega
    · refine ⟨⟨0, b, by simp⟩, by positivity, ?_⟩
      rintro _ rfl hd
      have := (dvd_iff (a := 1) (b := 1) (c := 0) (d := b)).mp (by simpa using hd)
      omega

/-- The moves `6, 2^N, 2^(N-1), …, 2`. -/
def sixThenPowers (N n : ℕ) : ℕ := if n = 0 then 6 else 2 ^ (N + 1 - n)

theorem sixThenPowers_one (N : ℕ) : sixThenPowers N 1 = 2 ^ N := rfl

/-- The moves `6, 2^N, 2^(N-1), …, 2` keep the rule: after `6` and `2^N`, the `N - 1` further
numbers `2^(N-1), …, 2` can follow. -/
theorem long_game (N : ℕ) : Legal TwoThree (sixThenPowers N) (N + 1) := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨⟨1, 1, by simp [sixThenPowers]⟩, by simp [sixThenPowers], by simp [named]⟩
  have hxn : sixThenPowers N n = 2 ^ (N + 1 - n) := ite_eq_right hpos.ne'
  rw [hxn]
  have h6 := (after_six (2 ^ (N + 1 - n))).mpr (Or.inl ⟨_, rfl⟩)
  refine ⟨h6.1, by positivity, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have hk : k < n := hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact h6.2.2 _ (by simp [sixThenPowers])
  · rw [show sixThenPowers N k = 2 ^ (N + 1 - k) from ite_eq_right hk0.ne',
      Nat.pow_dvd_pow_iff_le_right (by norm_num)]
    omega

/-- **set.order.game**: nothing can be named after `1`; the prime numbers in turn are a game that
never ends; `2^a 3^b` divides `2^c 3^d` if and only if `a ≤ c` and `b ≤ d`, and with these numbers
no game goes on for ever; after `6` only powers of `2` and of `3` remain; after `6` and `2^1000`
the `999` numbers `2^999, …, 2` can follow; and whatever bound `B` is proposed after the `6`, there
is a next number `2^N` after which more than `B` further numbers can follow. -/
theorem game :
    (∀ H : Set ℕ, 1 ∈ H → ∀ n, ¬ Allowed H n) ∧
    (StrictMono (Nat.nth Nat.Prime) ∧ Set.range (Nat.nth Nat.Prime) = {n | n.Prime} ∧
      ∀ L, Legal Set.univ (Nat.nth Nat.Prime) L) ∧
    (∀ a b c d : ℕ, 2 ^ a * 3 ^ b ∣ 2 ^ c * 3 ^ d ↔ a ≤ c ∧ b ≤ d) ∧
    (¬ ∃ x : ℕ → ℕ, ∀ L, Legal TwoThree x L) ∧
    (∀ n, (n ∈ TwoThree ∧ Allowed {6} n) ↔ (∃ a, n = 2 ^ a) ∨ ∃ b, n = 3 ^ b) ∧
    (∃ x : ℕ → ℕ, x 0 = 6 ∧ x 1 = 2 ^ 1000 ∧ (∀ k < 999, x (2 + k) = 2 ^ (999 - k)) ∧
      Legal TwoThree x (2 + 999)) ∧
    (∀ B : ℕ, ∃ N, ∃ x : ℕ → ℕ, x 0 = 6 ∧ x 1 = 2 ^ N ∧ ∃ m > B, Legal TwoThree x (2 + m)) := by
  refine ⟨fun H h => nothing_after_one h, ⟨Nat.nth_strictMono Nat.infinite_setOfPred_prime,
    Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime,
    fun L n hn => ⟨trivial, (primes_for_ever L n hn).2⟩⟩, fun _ _ _ _ => dvd_iff,
    fun ⟨x, hx⟩ => must_end x hx, after_six, ⟨sixThenPowers 1000, rfl, sixThenPowers_one 1000, fun k hk => ?_,
      long_game 1000⟩, fun B => ⟨B + 2, sixThenPowers (B + 2), rfl, rfl, B + 1, by omega, ?_⟩⟩
  · rw [show sixThenPowers 1000 (2 + k) = 2 ^ (1000 + 1 - (2 + k)) from ite_eq_right (by omega)]
    congr 1
    omega
  · rw [show 2 + (B + 1) = B + 2 + 1 by ring]
    exact long_game (B + 2)

end Arche.Lessons.Next.N8Order.NoMultiples
