import Arche.Lessons.SumsOfSquares.Which
import Arche.Lessons.Primes.Progressions
import Mathlib

/-! Long gaps between sums of two squares, the next sum of two squares, and three neighbours. -/

namespace Arche.Lessons.Next.N5SquareSums.GapsAndNeighbours

open Arche.Lessons.SumsOfSquares.Which (Rep criterion)

/-! ### Long gaps -/

/-- Step 1, the primes: there are `k` different primes that are `3` modulo `4`. -/
lemma primes (k : ℕ) : ∃ q : Fin k → ℕ, Function.Injective q ∧
    ∀ i, (q i).Prime ∧ q i % 4 = 3 := by
  have inf : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := Arche.Lessons.Primes.Progressions.three
  let f := inf.natEmbedding
  exact ⟨fun i => f i, fun i j h => Fin.ext (f.injective (Subtype.ext h)), fun i => (f i).2⟩

/-- Step 1, the congruences: `n + i ≡ q i` modulo `(q i)²` has infinitely many solutions `n ≥ 1`. -/
lemma congruences {k : ℕ} (q : Fin k → ℕ) (inj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) :
    {n : ℕ | 1 ≤ n ∧ ∀ i : Fin k, n + (i.val + 1) ≡ q i [MOD (q i)^2]}.Infinite := by
  have cop : Pairwise (Function.onFun Nat.Coprime fun i => (q i)^2) := fun i j h =>
    ((Nat.coprime_primes (hq i) (hq j)).mpr fun e => h (inj e)).pow 2 2
  -- `n ≡ q i - (i + 1)`, written without subtraction
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset
    (fun i => q i + ((q i)^2 - 1) * (i.val + 1)) (fun i => (q i)^2) Finset.univ
    (fun i _ => pow_ne_zero 2 (hq i).ne_zero) (fun i _ j _ h => cop h)
  have pos : 0 < ∏ i, (q i)^2 := Finset.prod_pos fun i _ => pow_pos (hq i).pos 2
  -- one can add multiples of the product of the moduli
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ => m + (t+1) * ∏ i, (q i)^2) (fun s t h => ?_) (fun t => ⟨?_, fun i => ?_⟩)
  · have := Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel h)
    omega
  · have := Nat.mul_pos t.succ_pos pos
    simp only [Nat.succ_eq_add_one] at this
    omega
  · have a : (t+1) * ∏ i, (q i)^2 ≡ 0 [MOD (q i)^2] :=
      Nat.modEq_zero_iff_dvd.mpr
        (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    have b := ((hm i (Finset.mem_univ i)).add a).add_right (i.val+1)
    refine b.trans ?_
    have e : q i + ((q i)^2 - 1) * (i.val + 1) + 0 + (i.val+1) = q i + (q i)^2 * (i.val+1) := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt (pow_pos (hq i).pos 2)
      rw [hs, show 0 + s + 1 - 1 = s by omega]
      ring
    change _ % _ = _ % _
    rw [e, Nat.add_mul_mod_self_left]

/-- Step 2. A number that is `q` modulo `q²`, for a prime `q ≡ 3` modulo `4`, is not a sum of two
squares: the exponent of `q` is `1`. -/
lemma fails {n q : ℕ} (hq : q.Prime) (h3 : q % 4 = 3) (h : n ≡ q [MOD q^2]) : ¬ Rep n := by
  have d : q ∣ n := (h.dvd_iff (dvd_pow_self q two_ne_zero)).mpr dvd_rfl
  have nd : ¬ q^2 ∣ n := fun c => by
    have := Nat.le_of_dvd hq.pos ((h.dvd_iff dvd_rfl).mp c)
    nlinarith [hq.two_le]
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => nd (e ▸ dvd_zero _)
  have one : n.factorization q = 1 := by
    apply le_antisymm
    · by_contra! c
      exact nd ((hq.pow_dvd_iff_le_factorization pos.ne').mpr c)
    · exact (hq.dvd_iff_one_le_factorization pos.ne').mp d
  intro r
  have := (criterion.2 n pos).mp r q hq h3
  rw [one] at this
  exact absurd this (by decide)

/-- nt.counting-squares.gaps.proof. For every `k ≥ 1` there are infinitely many `n ≥ 1` such that
none of `n + 1, …, n + k` is a sum of two squares of integers. The last part is the remark: `9` is
divisible by `3` and is a sum of two squares. -/
theorem gaps :
    (∀ k : ℕ, 1 ≤ k → {n : ℕ | 1 ≤ n ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k → ¬ ∃ x y : ℤ, ((n + i : ℕ) : ℤ) = x^2 + y^2}.Infinite) ∧
    (3 ∣ 9 ∧ ∃ x y : ℤ, (9 : ℤ) = x^2 + y^2) := by
  refine ⟨fun k _ => ?_, by decide, 3, 0, by norm_num⟩
  obtain ⟨q, inj, hq⟩ := primes k
  refine (congruences q inj fun i => (hq i).1).mono ?_
  rintro n ⟨h1, hn⟩
  refine ⟨h1, fun i a b => ?_⟩
  have := hn ⟨i-1, by omega⟩
  simp only [show i - 1 + 1 = i by omega] at this
  exact fails (hq _).1 (hq _).2 this

/-! ### The next sum of two squares -/

/-- Step 1. `x` is the largest integer with `x² ≤ n`; for `r = n - x²` we have `0 ≤ r ≤ 2√n`. -/
lemma rest (n : ℕ) : ∃ x : ℕ, x^2 ≤ n ∧ (∀ z : ℕ, z^2 ≤ n → z ≤ x) ∧
    ((n:ℝ) - x^2) ≤ 2 * √n := by
  have le : (Nat.sqrt n)^2 ≤ n := Nat.sqrt_le' n
  have lt : n < (Nat.sqrt n + 1)^2 := Nat.lt_succ_sqrt' n
  refine ⟨Nat.sqrt n, le, fun z hz => Nat.le_sqrt'.mpr hz, ?_⟩
  have a : (Nat.sqrt n : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast le)
  have b : (n:ℝ) + 1 ≤ (Nat.sqrt n + 1)^2 := by exact_mod_cast lt
  nlinarith

/-- Step 2. The smallest integer `y ≥ √r` has `r ≤ y² < r + 2√r + 1`. -/
lemma fill {r : ℝ} (hr : 0 ≤ r) : r ≤ (⌈√r⌉₊ : ℝ)^2 ∧ (⌈√r⌉₊ : ℝ)^2 < r + 2*√r + 1 := by
  have a := Nat.le_ceil √r
  have b := Nat.ceil_lt_add_one (Real.sqrt_nonneg r)
  have s := Real.sq_sqrt hr
  have p := Real.sqrt_nonneg r
  constructor <;> nlinarith

/-- nt.counting-squares.next.proof. For every integer `n ≥ 1` there are integers `x, y ≥ 0` with
`n ≤ x² + y² < n + 2√2 n^(1/4) + 1`. -/
theorem next (n : ℕ) (_hn : 1 ≤ n) : ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ (n : ℤ) ≤ x^2 + y^2 ∧
    ((x^2 + y^2 : ℤ) : ℝ) < n + 2 * √2 * (n:ℝ)^(1/4 : ℝ) + 1 := by
  obtain ⟨x, hx, -, hr⟩ := rest n
  have r0 : (0:ℝ) ≤ n - x^2 := sub_nonneg.mpr (by exact_mod_cast hx)
  obtain ⟨lo, hi⟩ := fill r0
  set y := ⌈√((n:ℝ) - x^2)⌉₊
  have root : √((n:ℝ) - x^2) ≤ √2 * (n:ℝ)^(1/4 : ℝ) := by
    refine (Real.sqrt_le_sqrt hr).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (√(n:ℝ)), Real.sqrt_eq_rpow (n:ℝ),
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  refine ⟨x, y, by positivity, by positivity, ?_, ?_⟩
  · have : (n:ℝ) ≤ x^2 + y^2 := by linarith
    exact_mod_cast this
  · push_cast
    linarith

/-! ### Three neighbours -/

/-- Step 1. -/
lemma three (k : ℤ) :
    4*k^4 + 4*k^2 = (2*k^2)^2 + (2*k)^2 ∧
    4*k^4 + 4*k^2 + 1 = (2*k^2+1)^2 + 0^2 ∧
    4*k^4 + 4*k^2 + 2 = (2*k^2+1)^2 + 1^2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Step 2. A sum of two squares is not `3` modulo `4`, because squares are `0` or `1`. -/
lemma notThree (x y : ℤ) : (x^2 + y^2) % 4 ≠ 3 := by
  have s (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
    · left; rw [show (2*k)^2 = 4*k^2 by ring]; omega
    · right; rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega
  have := s x
  have := s y
  omega

/-- x.nt.counting-squares.three-neighbours.solution. For `k ≥ 1` the numbers `n`, `n + 1`, `n + 2`
with `n = 4k⁴ + 4k²` are sums of two squares; so there are infinitely many such `n ≥ 1`. No four
consecutive integers are all sums of two squares. The last part has the numbers for `k = 1, 2`. -/
theorem threeNeighbours :
    (∀ k : ℕ, 1 ≤ k → ∀ i : ℕ, i ≤ 2 →
      ∃ x y : ℤ, ((4*k^4 + 4*k^2 + i : ℕ) : ℤ) = x^2 + y^2) ∧
    {n : ℕ | 1 ≤ n ∧ ∀ i : ℕ, i ≤ 2 → ∃ x y : ℤ, ((n + i : ℕ) : ℤ) = x^2 + y^2}.Infinite ∧
    (∀ n : ℤ, ¬ ∀ i : ℤ, 0 ≤ i → i ≤ 3 → ∃ x y : ℤ, n + i = x^2 + y^2) ∧
    (4*1^4 + 4*1^2 = 8 ∧ 4*2^4 + 4*2^2 = 80) := by
  have main (k : ℕ) (i : ℕ) (hi : i ≤ 2) :
      ∃ x y : ℤ, ((4*k^4 + 4*k^2 + i : ℕ) : ℤ) = x^2 + y^2 := by
    obtain ⟨a, b, c⟩ := three k
    interval_cases i
    · exact ⟨_, _, by push_cast; simpa using a⟩
    · exact ⟨_, _, by push_cast; exact b⟩
    · exact ⟨_, _, by push_cast; exact c⟩
  refine ⟨fun k _ => main k, ?_, fun n h => ?_, by norm_num⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => 4*(k+1)^4 + 4*(k+1)^2) ?_ fun k => ⟨?_, main (k+1)⟩
    · refine StrictMono.injective fun a b h => ?_
      have h' : a + 1 < b + 1 := by omega
      have := Nat.pow_lt_pow_left h' (n := 4) (by decide)
      have := Nat.pow_lt_pow_left h' (n := 2) (by decide)
      show 4*(a+1)^4 + 4*(a+1)^2 < 4*(b+1)^4 + 4*(b+1)^2
      omega
    · have : 0 < (k+1)^2 := by positivity
      show 1 ≤ 4*(k+1)^4 + 4*(k+1)^2
      omega
  · obtain ⟨x, y, e⟩ := h ((3 - n) % 4) (by omega) (by omega)
    apply notThree x y
    omega

end Arche.Lessons.Next.N5SquareSums.GapsAndNeighbours
