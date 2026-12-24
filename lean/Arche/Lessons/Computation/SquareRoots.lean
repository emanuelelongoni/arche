import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# Square roots modulo a prime

Certifies `nt.computation.square-roots.proof`. The procedure of Tonelli and Shanks is defined
here as in the statement and does not use a square root algorithm of a library.
-/

open scoped Classical

noncomputable section
namespace Arche.Lessons.Computation.SquareRoots

variable {p : ℕ} [Fact p.Prime]

/-- The least integer `i ≥ 1` with `t ^ (2 ^ i) = 1`. -/
def level (t : ZMod p) : ℕ := sInf {i | 1 ≤ i ∧ t ^ 2 ^ i = 1}

/-- One round for the pair `(R, t)`: with `b = c ^ (2 ^ (s - i - 1))` it becomes
`(R * b, t * b ^ 2)`. -/
def round (s : ℕ) (c : ZMod p) (x : ZMod p × ZMod p) : ZMod p × ZMod p :=
  let b := c ^ 2 ^ (s - level x.2 - 1)
  (x.1 * b, x.2 * b ^ 2)

/-- The pair `(R, t)` after `n` rounds, from `R = a ^ ((m + 1) / 2)` and `t = a ^ m`, with
`c = z ^ m`. -/
def run (s m : ℕ) (z a : ZMod p) (n : ℕ) : ZMod p × ZMod p :=
  (round s (z ^ m))^[n] (a ^ ((m + 1) / 2), a ^ m)

lemma run_succ (s m : ℕ) (z a : ZMod p) (n : ℕ) :
    run s m z a (n + 1) = round s (z ^ m) (run s m z a n) :=
  Function.iterate_succ_apply' _ _ _

/-- The least exponent has its two properties as soon as some exponent has them. -/
lemma level_spec {t : ZMod p} {e : ℕ} (he : 1 ≤ e) (h : t ^ 2 ^ e = 1) :
    1 ≤ level t ∧ t ^ 2 ^ level t = 1 ∧ level t ≤ e := by
  have hmem := Nat.sInf_mem (s := {i | 1 ≤ i ∧ t ^ 2 ^ i = 1}) ⟨e, he, h⟩
  exact ⟨hmem.1, hmem.2, Nat.sInf_le ⟨he, h⟩⟩

/-- Step 1: `R ^ 2 = a * t` at the start and after every round. -/
lemma invariant (s : ℕ) {m : ℕ} (hm : Odd m) (z a : ZMod p) (n : ℕ) :
    (run s m z a n).1 ^ 2 = a * (run s m z a n).2 := by
  induction n with
  | zero =>
    obtain ⟨l, rfl⟩ := hm
    change (a ^ ((2 * l + 1 + 1) / 2)) ^ 2 = a * a ^ (2 * l + 1)
    rw [show (2 * l + 1 + 1) / 2 = l + 1 by omega]
    ring
  | succ n ih =>
    rw [run_succ]
    simp only [round]
    rw [mul_pow, ih, mul_assoc]

/-- The exponent `(p - 1) / 2` in the notation of the statement. -/
lemma half {s m : ℕ} (hs : 1 ≤ s) (hp : p - 1 = 2 ^ s * m) : p / 2 = m * 2 ^ (s - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h1 := (Fact.out : p.Prime).one_lt
  rw [Nat.add_sub_cancel]
  have h2 : p - 1 = 2 * (m * 2 ^ r) := by rw [hp]; ring
  omega

/-- Step 2: at the start `t ^ (2 ^ (s - 1)) = 1`, by Euler's criterion. -/
lemma start {s m : ℕ} (hs : 1 ≤ s) (hp : p - 1 = 2 ^ s * m) {a : ZMod p} (ha : a ≠ 0)
    (hsq : IsSquare a) : (a ^ m) ^ 2 ^ (s - 1) = 1 := by
  rw [← pow_mul, ← half hs hp]
  exact (ZMod.euler_criterion p ha).1 hsq

/-- Euler's criterion for the nonsquare: `c ^ (2 ^ (s - 1)) = -1`. -/
lemma nonsquare {s m : ℕ} (hs : 1 ≤ s) (hp : p - 1 = 2 ^ s * m) {z : ZMod p}
    (hz : ¬ IsSquare z) : (z ^ m) ^ 2 ^ (s - 1) = -1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz (IsSquare.zero)
  rw [← pow_mul, ← half hs hp]
  exact (ZMod.pow_div_two_eq_neg_one_or_one p hz0).resolve_left
    fun h => hz ((ZMod.euler_criterion p hz0).2 h)

/-- Step 3: one round. If `t ≠ 1` and the least exponent `i` is at most `s - 1`, the new error
`t * b ^ 2` satisfies `(t * b ^ 2) ^ (2 ^ (i - 1)) = 1`. -/
lemma one_round {s : ℕ} {c t : ZMod p} (hc : c ^ 2 ^ (s - 1) = -1) (ht : t ≠ 1)
    (h1 : 1 ≤ level t) (hpow : t ^ 2 ^ level t = 1) (hle : level t ≤ s - 1) :
    (t * (c ^ 2 ^ (s - level t - 1)) ^ 2) ^ 2 ^ (level t - 1) = 1 := by
  -- the element `y`
  have hy2 : (t ^ 2 ^ (level t - 1)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel h1, hpow]
  have hy1 : t ^ 2 ^ (level t - 1) ≠ 1 := by
    intro h
    rcases Nat.eq_or_lt_of_le h1 with hi | hi
    · rw [← hi] at h
      exact ht (by simpa using h)
    · have := (level_spec (t := t) (e := level t - 1) (by omega) h).2.2
      omega
  have hy : t ^ 2 ^ (level t - 1) = -1 :=
    (mul_self_eq_one_iff.1 ((sq _).symm.trans hy2)).resolve_left hy1
  -- the power of `b ^ 2`
  have hb : ((c ^ 2 ^ (s - level t - 1)) ^ 2) ^ 2 ^ (level t - 1) = -1 := by
    rw [← hc, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    congr 2
    omega
  rw [mul_pow, hy, hb]
  ring

/-- Step 4, the numbers `i` decrease: if `t ≠ 1` before each of the first `n` rounds, then
`t ^ (2 ^ (s - 1 - n)) = 1` after them, and there is still room for them, `n ≤ s - 1`. -/
lemma decrease {s m : ℕ} (hs : 1 ≤ s) (hp : p - 1 = 2 ^ s * m) {z a : ZMod p}
    (hz : ¬ IsSquare z) (ha : a ≠ 0) (hsq : IsSquare a) (n : ℕ)
    (h : ∀ j < n, (run s m z a j).2 ≠ 1) :
    n ≤ s - 1 ∧ (run s m z a n).2 ^ 2 ^ (s - 1 - n) = 1 := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, start hs hp ha hsq⟩
  | succ n ih =>
    obtain ⟨hn, hpow⟩ := ih fun j hj => h j (by omega)
    have ht := h n (by omega)
    -- the exponent is not `0`, because `t ≠ 1`
    have he : 1 ≤ s - 1 - n := by
      by_contra h0
      rw [show s - 1 - n = 0 by omega] at hpow
      exact ht (by simpa using hpow)
    obtain ⟨h1, h2, h3⟩ := level_spec he hpow
    refine ⟨by omega, ?_⟩
    have hr := one_round (nonsquare hs hp hz) ht h1 h2 (by omega)
    rw [run_succ]
    -- the least exponent of the next round is at most `i - 1 ≤ s - 1 - (n + 1)`
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      (show level (run s m z a n).2 - 1 ≤ s - 1 - (n + 1) by omega)
    rw [hd, pow_add, pow_mul]
    exact (congrArg (· ^ 2 ^ d) hr).trans (one_pow _)

/-- `nt.computation.square-roots.proof`. There is a number `N ≤ s - 1` of rounds such that
`t ≠ 1` before each of them and `t = 1` after them. In each round the least `i ≥ 1` with
`t ^ (2 ^ i) = 1` exists and is at most `s - 1`; these numbers decrease strictly. At the end
`R ^ 2 = a`. That `p` is odd follows from `p - 1 = 2 ^ s * m` with `s ≥ 1`. -/
theorem squareRoots {s m : ℕ} (hs : 1 ≤ s) (hm : Odd m) (hp : p - 1 = 2 ^ s * m)
    (z a : ℤ) (hz : ¬ IsSquare (z : ZMod p)) (ha : ¬ (p : ℤ) ∣ a) (hsq : IsSquare (a : ZMod p)) :
    ∃ N ≤ s - 1,
      (∀ n < N, (run s m (z : ZMod p) a n).2 ≠ 1 ∧
        IsLeast {i | 1 ≤ i ∧ (run s m (z : ZMod p) a n).2 ^ 2 ^ i = 1}
          (level (run s m (z : ZMod p) a n).2) ∧
        level (run s m (z : ZMod p) a n).2 ≤ s - 1) ∧
      (∀ n, n + 1 < N → level (run s m (z : ZMod p) a (n + 1)).2 <
        level (run s m (z : ZMod p) a n).2) ∧
      (run s m (z : ZMod p) a N).2 = 1 ∧ (run s m (z : ZMod p) a N).1 ^ 2 = a := by
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  have hdec := decrease hs hp hz ha0 hsq
  -- the rounds stop, because there is no room for `s` of them
  have hstop : ∃ n, (run s m (z : ZMod p) a n).2 = 1 := by
    by_contra h
    push Not at h
    have := (hdec s fun j _ => h j).1
    omega
  let N := Nat.find hstop
  have hbefore : ∀ j < N, (run s m (z : ZMod p) a j).2 ≠ 1 := fun j hj => Nat.find_min hstop hj
  have hlevel : ∀ n < N, 1 ≤ level (run s m (z : ZMod p) a n).2 ∧
      (run s m (z : ZMod p) a n).2 ^ 2 ^ level (run s m (z : ZMod p) a n).2 = 1 ∧
      level (run s m (z : ZMod p) a n).2 ≤ s - 1 := by
    intro n hn
    obtain ⟨_, hpow⟩ := hdec n fun j hj => hbefore j (by omega)
    have h1 := (hdec (n + 1) fun j hj => hbefore j (by omega)).1
    obtain ⟨h2, h3, h4⟩ := level_spec (by omega) hpow
    exact ⟨h2, h3, by omega⟩
  have hend : (run s m (z : ZMod p) a N).2 = 1 := Nat.find_spec hstop
  refine ⟨N, (hdec N hbefore).1, fun n hn => ⟨hbefore n hn, ?_, (hlevel n hn).2.2⟩, ?_, hend, ?_⟩
  · exact ⟨⟨(hlevel n hn).1, (hlevel n hn).2.1⟩, fun e he => (level_spec he.1 he.2).2.2⟩
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := hlevel n (by omega)
    have hr := one_round (nonsquare hs hp hz) (hbefore n (by omega)) h1 h2 h3
    -- `i = 1` would give `t = 1` after the round
    have hne : level (run s m (z : ZMod p) a n).2 ≠ 1 := by
      intro hi
      apply hbefore (n + 1) hn
      rw [run_succ]
      rw [hi] at hr
      simpa [round, hi] using hr
    have := (level_spec (t := (run s m (z : ZMod p) a (n + 1)).2)
      (e := level (run s m (z : ZMod p) a n).2 - 1) (by omega) (by rw [run_succ]; exact hr)).2.2
    omega
  · rw [invariant s hm, hend, mul_one]

/-- The case `p ≡ 3 mod 4` of the statement: `s = 1`, there is no round, and
`a ^ ((p + 1) / 4)` is a square root of `a`. -/
theorem threeModFour (h3 : p % 4 = 3) {s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    (hp : p - 1 = 2 ^ s * m) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hsq : IsSquare (a : ZMod p)) :
    s = 1 ∧ (a : ZMod p) ^ m = 1 ∧ ((a : ZMod p) ^ ((p + 1) / 4)) ^ 2 = a := by
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  have hs1 : s = 1 := by
    by_contra hne
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s by omega)
    have : p - 1 = 4 * (2 ^ r * m) := by rw [hp]; ring
    omega
  subst hs1
  -- the start of the procedure has already `t = 1`
  have ht : (a : ZMod p) ^ m = 1 := by simpa using start le_rfl hp ha0 hsq
  have hR := invariant 1 hm (0 : ZMod p) (a : ZMod p) 0
  change ((a : ZMod p) ^ ((m + 1) / 2)) ^ 2 = a * (a : ZMod p) ^ m at hR
  rw [ht, mul_one] at hR
  refine ⟨rfl, ht, ?_⟩
  rwa [show (p + 1) / 4 = (m + 1) / 2 by omega]

/-- The remark of the statement: half of the numbers `1, …, p - 1` can serve as `z`. -/
theorem halfNonsquares (hodd : p ≠ 2) :
    2 * ((Finset.Icc 1 (p - 1)).filter fun z : ℕ => ¬ IsSquare (z : ZMod p)).card = p - 1 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  -- the values of the quadratic character have the sum zero
  have hsum := quadraticChar_sum_zero hchar
  have hsplit : ∀ x : ZMod p, quadraticChar (ZMod p) x =
      (if x ≠ 0 then 1 else 0) - 2 * (if ¬ IsSquare x then 1 else 0) := by
    intro x
    rw [quadraticChar_apply, quadraticCharFun]
    by_cases h0 : x = 0
    · simp [h0]
    · by_cases h : IsSquare x <;> simp [h0, h]
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole] at hsum
  have h1 : (Finset.univ.filter fun x : ZMod p => x ≠ 0).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have h2 : ((Finset.Icc 1 (p - 1)).filter fun z : ℕ => ¬ IsSquare (z : ZMod p)).card =
      (Finset.univ.filter fun x : ZMod p => ¬ IsSquare x).card := by
    refine Finset.card_bij (fun z _ => (z : ZMod p)) ?_ ?_ ?_
    · intro z hz
      simpa using (Finset.mem_filter.1 hz).2
    · intro x hx y hy h
      have hx' := Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1
      have hy' := Finset.mem_Icc.1 (Finset.mem_filter.1 hy).1
      have h' := (ZMod.natCast_eq_natCast_iff' x y p).1 h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    · intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      have hx0 : x.val ≠ 0 := by
        intro h
        rw [ZMod.val_eq_zero] at h
        exact hx' (h ▸ IsSquare.zero)
      have hlt := ZMod.val_lt x
      exact ⟨x.val, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simpa using hx'⟩,
        by simp⟩
  rw [h1] at hsum
  rw [h2]
  omega

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- The example of the statement: `p = 13`, `z = 2`, `a = 10`. One round leads from `(9, -1)` to
`(7, 1)`. -/
theorem example_thirteen :
    run 2 3 (2 : ZMod 13) 10 0 = (9, -1) ∧ level (-1 : ZMod 13) = 1 ∧
      run 2 3 (2 : ZMod 13) 10 1 = (7, 1) ∧ (7 : ZMod 13) ^ 2 = 10 := by
  have h0 : run 2 3 (2 : ZMod 13) 10 0 = (9, -1) := by
    change ((10 : ZMod 13) ^ 2, (10 : ZMod 13) ^ 3) = (9, -1)
    decide
  have hl : level (-1 : ZMod 13) = 1 := by
    have := level_spec (t := (-1 : ZMod 13)) (e := 1) le_rfl (by decide)
    omega
  refine ⟨h0, hl, ?_, by decide⟩
  rw [run_succ, h0]
  simp only [round, hl]
  decide

end Arche.Lessons.Computation.SquareRoots
