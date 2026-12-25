import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Assignments

/-!
Certificates for what the assignments of the inquiry `contraction`
(`library/inquiries/contraction.yaml`) assert or let the reader find: the five equations of
`programs`, and the bound of `rounding`.
-/

/-! ## Definitions that mention themselves -/

/-- One step of the walk of Collatz on the positive integers: halve an even number, and
replace an odd `n` by `3n + 1`. -/
def collatz (n : ℕ+) : ℕ+ :=
  if h : Even (n : ℕ) then
    ⟨(n : ℕ) / 2, Nat.div_pos (Nat.le_of_dvd n.pos h.two_dvd) two_pos⟩
  else 3 * n + 1

/-- On even numbers the step halves. -/
theorem collatz_even (n : ℕ+) (h : Even (n : ℕ)) : (collatz n : ℕ) = n / 2 := by
  simp [collatz, h]

/-- On odd numbers the step is `3n + 1`. -/
theorem collatz_odd (n : ℕ+) (h : Odd (n : ℕ)) : (collatz n : ℕ) = 3 * n + 1 := by
  simp [collatz, Nat.not_even_iff_odd.2 h]

/-- The first equation: `f(1) = 1`, and `f(n) = n f(n - 1)` for `n ≥ 2`. -/
def Eq1 (f : ℕ+ → ℤ) : Prop :=
  f 1 = 1 ∧ ∀ n : ℕ+, 2 ≤ n → f n = (n : ℕ) * f (n - 1)

/-- The second equation: `f(1) = f(2) = 1`, and `f(n) = f(n - 1) + f(n - 2)` for `n ≥ 3`. -/
def Eq2 (f : ℕ+ → ℤ) : Prop :=
  f 1 = 1 ∧ f 2 = 1 ∧ ∀ n : ℕ+, 3 ≤ n → f n = f (n - 1) + f (n - 2)

/-- The third equation: `f(n) = f(n + 1)` for all `n`. -/
def Eq3 (f : ℕ+ → ℤ) : Prop := ∀ n : ℕ+, f n = f (n + 1)

/-- The fourth equation: `f(n) = f(n + 1) + 1` for odd `n`, and `f(n) = f(n - 1) + 1` for
even `n`. -/
def Eq4 (f : ℕ+ → ℤ) : Prop :=
  ∀ n : ℕ+, (Odd (n : ℕ) → f n = f (n + 1) + 1) ∧ (Even (n : ℕ) → f n = f (n - 1) + 1)

/-- The fifth equation: `f(1) = 0`, and for `n ≥ 2` the value `f(n)` is `1 + f(n / 2)` if `n`
is even and `1 + f(3n + 1)` if `n` is odd. -/
def Eq5 (f : ℕ+ → ℤ) : Prop := f 1 = 0 ∧ ∀ n : ℕ+, 2 ≤ n → f n = 1 + f (collatz n)

/-- The walk from `n` comes to `1`. -/
def Reaches (n : ℕ+) : Prop := ∃ k : ℕ, collatz^[k] n = 1

private theorem two_le {n : ℕ+} (h : n ≠ 1) : 2 ≤ n := by
  have h1 : (n : ℕ) ≠ 1 := fun e => h (PNat.coe_injective e)
  have h2 := n.pos
  change (2 : ℕ) ≤ n
  omega

private theorem reaches_step {n : ℕ+} (h : n ≠ 1) : Reaches (collatz n) ↔ Reaches n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact absurd hk h
    | succ k => exact ⟨k, hk⟩

/-- The note of `programs`: the fifth equation has exactly one solution if and only if the
walk of Collatz comes to `1` from every positive integer. -/
theorem fifth : (∃! f : ℕ+ → ℤ, Eq5 f) ↔ ∀ n : ℕ+, Reaches n := by
  classical
  constructor
  · rintro ⟨f, ⟨h1, hf⟩, huniq⟩ n
    by_contra hn
    have hg : Eq5 (fun m => f m + if Reaches m then 0 else 1) := by
      refine ⟨by simp [h1, show Reaches 1 from ⟨0, rfl⟩], fun m hm => ?_⟩
      have hm1 : m ≠ 1 := by rintro rfl; exact absurd hm (by decide)
      simp only [reaches_step hm1, hf m hm]
      ring
    have := congrFun (huniq _ hg) n
    simp [hn] at this
  · intro h
    refine ⟨fun n => (Nat.find (h n) : ℤ), ⟨?_, fun n hn => ?_⟩, ?_⟩
    · have : Nat.find (h 1) = 0 := (Nat.find_eq_zero _).2 rfl
      simp [this]
    · have hn1 : n ≠ 1 := by rintro rfl; exact absurd hn (by decide)
      have : Nat.find (h n) = Nat.find (h (collatz n)) + 1 :=
        Nat.find_comp_succ (h n) (h (collatz n)) hn1
      simp only [this]
      push_cast
      ring
    · rintro g ⟨g1, hg⟩
      have key : ∀ (k : ℕ) (n : ℕ+), Nat.find (h n) = k → g n = k := by
        intro k
        induction k with
        | zero =>
          intro n hn
          have : n = 1 := (Nat.find_eq_zero (h n)).1 hn
          simp [this, g1]
        | succ k ih =>
          intro n hn
          have hn1 : n ≠ 1 := fun e => by
            rw [(Nat.find_eq_zero (h n)).2 e] at hn
            omega
          have h2 : Nat.find (h n) = Nat.find (h (collatz n)) + 1 :=
            Nat.find_comp_succ (h n) (h (collatz n)) hn1
          rw [hg n (two_le hn1), ih (collatz n) (by omega)]
          push_cast
          ring
      funext n
      exact key _ n rfl

private theorem pred_coe {n : ℕ+} (h : 2 ≤ n) : ((n - 1 : ℕ+) : ℕ) = n - 1 := by
  have h' : (1 : ℕ+) < n := lt_of_lt_of_le (by decide) h
  simp [PNat.sub_coe, h']

/-- The first equation has exactly one solution, `n!`. -/
theorem first : Eq1 (fun n => ((n : ℕ).factorial : ℤ)) ∧ ∃! f : ℕ+ → ℤ, Eq1 f := by
  have hs : Eq1 (fun n => ((n : ℕ).factorial : ℤ)) := by
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [pred_coe hn]
    exact_mod_cast (Nat.mul_factorial_pred n.pos.ne').symm
  suffices huniq : ∀ f g : ℕ+ → ℤ, Eq1 f → Eq1 g → g = f from
    ⟨hs, _, hs, fun g hg => huniq _ g hs hg⟩
  intro f g hf hg
  funext n
  induction n using PNat.recOn with
  | one => rw [hg.1, hf.1]
  | succ n ih =>
    have h2 : 2 ≤ n + 1 := two_le fun e => by
      have := congrArg PNat.val e
      have := n.pos
      simp at *
    rw [hg.2 _ h2, hf.2 _ h2, PNat.add_sub, ih]

/-- The second equation has exactly one solution, the numbers of Fibonacci. -/
theorem second : Eq2 (fun n => (Nat.fib n : ℤ)) ∧ ∃! f : ℕ+ → ℤ, Eq2 f := by
  have hsub : ∀ n : ℕ+, 3 ≤ n → ((n - 1 : ℕ+) : ℕ) = n - 1 ∧ ((n - 2 : ℕ+) : ℕ) = n - 2 := by
    intro n hn
    have h1 : (1 : ℕ+) < n := lt_of_lt_of_le (by decide) hn
    have h2 : (2 : ℕ+) < n := lt_of_lt_of_le (by decide) hn
    simp [PNat.sub_coe, h1, h2]
  have hs : Eq2 (fun n => (Nat.fib n : ℤ)) := by
    refine ⟨by simp, by simp, fun n hn => ?_⟩
    simp only [(hsub n hn).1, (hsub n hn).2]
    obtain ⟨m, hm⟩ : ∃ m, (n : ℕ) = m + 2 :=
      ⟨n - 2, by have : (3 : ℕ) ≤ n := hn; omega⟩
    rw [hm, Nat.fib_add_two]
    push_cast [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    ring
  suffices huniq : ∀ f g : ℕ+ → ℤ, Eq2 f → Eq2 g → g = f from
    ⟨hs, _, hs, fun g hg => huniq _ g hs hg⟩
  intro f g hf hg
  funext n
  induction n using PNat.strongInductionOn with
  | _ n ih =>
    by_cases h3 : 3 ≤ n
    · have h3' : (3 : ℕ) ≤ n := h3
      rw [hg.2.2 n h3, hf.2.2 n h3, ih (n - 1), ih (n - 2)]
      · change ((n - 2 : ℕ+) : ℕ) < n
        rw [(hsub n h3).2]; omega
      · change ((n - 1 : ℕ+) : ℕ) < n
        rw [(hsub n h3).1]; omega
    · have h3' : ¬ (3 : ℕ) ≤ n := h3
      have hpos := n.pos
      rcases (by omega : (n : ℕ) = 1 ∨ (n : ℕ) = 2) with h | h
      · rw [show n = 1 from PNat.coe_injective h, hg.1, hf.1]
      · rw [show n = 2 from PNat.coe_injective h, hg.2.1, hf.2.1]

/-- The solutions of the third equation are exactly the constant functions, and there are
infinitely many. -/
theorem third :
    {f : ℕ+ → ℤ | Eq3 f} = Set.range (fun c : ℤ => fun _ : ℕ+ => c) ∧
      {f : ℕ+ → ℤ | Eq3 f}.Infinite := by
  have h : {f : ℕ+ → ℤ | Eq3 f} = Set.range (fun c : ℤ => fun _ : ℕ+ => c) := by
    ext f
    constructor
    · intro hf
      refine ⟨f 1, funext fun n => ?_⟩
      induction n using PNat.recOn with
      | one => rfl
      | succ n ih => exact ih.trans (hf n)
    · rintro ⟨c, rfl⟩ n
      rfl
  refine ⟨h, h ▸ Set.infinite_range_of_injective fun a b hab => congrFun hab 1⟩

/-- The fourth equation has no solution. -/
theorem fourth : ¬ ∃ f : ℕ+ → ℤ, Eq4 f := by
  rintro ⟨f, hf⟩
  have h1 : f 1 = f 2 + 1 := (hf 1).1 (by decide)
  have h2 : f 2 = f 1 + 1 := (hf 2).2 (by decide)
  omega

/-! ## A walker who makes mistakes -/

/-- The bound of `rounding`. Let `T` bring points closer by the factor `q < 1`, and let it
leave `p` alone. If each step of the walk misses `T` by at most `ε`, then after `n` steps the
walk is at most `q ^ n * d(x₀, p) + ε / (1 - q)` away from `p`. -/
theorem mistakes {X : Type*} [MetricSpace X] {T : X → X} {q ε : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y) {p : X} (hp : T p = p) {x : ℕ → X}
    (hx : ∀ n, dist (x (n + 1)) (T (x n)) ≤ ε) (n : ℕ) :
    dist (x n) p ≤ q ^ n * dist (x 0) p + ε / (1 - q) := by
  have hq : 0 < 1 - q := by linarith
  have hε : 0 ≤ ε := dist_nonneg.trans (hx 0)
  induction n with
  | zero =>
    have := div_nonneg hε hq.le
    simpa using this
  | succ n ih =>
    have e : ε + q * (ε / (1 - q)) = ε / (1 - q) := by
      field_simp
      ring
    calc dist (x (n + 1)) p ≤ dist (x (n + 1)) (T (x n)) + dist (T (x n)) (T p) := by
          simpa [hp] using dist_triangle (x (n + 1)) (T (x n)) p
      _ ≤ ε + q * dist (x n) p := add_le_add (hx n) (hT _ _)
      _ ≤ ε + q * (q ^ n * dist (x 0) p + ε / (1 - q)) := by gcongr
      _ = q ^ (n + 1) * dist (x 0) p + (ε + q * (ε / (1 - q))) := by ring
      _ = _ := by rw [e]

/-- In the long run: from some step on, the walk is less than `ε / (1 - q) + δ` away from `p`,
for each `δ > 0`. -/
theorem long_run {X : Type*} [MetricSpace X] {T : X → X} {q ε : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ q * dist x y) {p : X} (hp : T p = p) {x : ℕ → X}
    (hx : ∀ n, dist (x (n + 1)) (T (x n)) ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, dist (x n) p < ε / (1 - q) + δ := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (dist (x 0) p)
  rw [zero_mul] at hl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hl.eventually_lt_const hδ)
  exact ⟨N, fun n hn => by linarith [mistakes h0 h1 hT hp hx n, hN n hn]⟩

/-- No smaller bound serves for all: for each `q` with `0 ≤ q < 1` and each `ε ≥ 0` the map
`x ↦ q x` of the real line, which leaves `0` alone and multiplies all distances by `q`, has a
walk that misses it by exactly `ε` in each step and is always `ε / (1 - q)` away from `0`. -/
theorem reached {q ε : ℝ} (h1 : q < 1) (h0 : 0 ≤ q) (hε : 0 ≤ ε) :
    ∃ (T : ℝ → ℝ) (p : ℝ) (x : ℕ → ℝ), (∀ a b, dist (T a) (T b) = q * dist a b) ∧ T p = p ∧
      (∀ n, dist (x (n + 1)) (T (x n)) = ε) ∧ ∀ n, dist (x n) p = ε / (1 - q) := by
  have hq : 0 < 1 - q := by linarith
  refine ⟨fun a => q * a, 0, fun _ => ε / (1 - q), fun a b => ?_, by simp, fun _ => ?_,
    fun _ => ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg h0]
  · have e : ε / (1 - q) - q * (ε / (1 - q)) = ε := by
      field_simp
    rw [Real.dist_eq, e, abs_of_nonneg hε]
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hε hq.le)]

/-- The note of `rounding`: for `q = 1/2` and `ε = 1/10` every such walk is in the long run
less than `1/5 + δ` away from `p`, for each `δ > 0`, and there is one on the real line that is
always exactly `1/5` away. -/
theorem one_fifth :
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (p : X) (x : ℕ → X),
      (∀ a b, dist (T a) (T b) ≤ 1 / 2 * dist a b) → T p = p →
      (∀ n, dist (x (n + 1)) (T (x n)) ≤ 1 / 10) →
      ∀ δ > 0, ∃ N, ∀ n ≥ N, dist (x n) p < 1 / 5 + δ) ∧
    ∃ (T : ℝ → ℝ) (p : ℝ) (x : ℕ → ℝ), (∀ a b, dist (T a) (T b) = 1 / 2 * dist a b) ∧
      T p = p ∧ (∀ n, dist (x (n + 1)) (T (x n)) = 1 / 10) ∧ ∀ n, dist (x n) p = 1 / 5 := by
  have e : (1 / 10 : ℝ) / (1 - 1 / 2) = 1 / 5 := by norm_num
  constructor
  · intro X _ T p x hT hp hx δ hδ
    simpa only [e] using long_run (by norm_num) (by norm_num) hT hp hx hδ
  · simpa only [e] using reached (q := 1 / 2) (ε := 1 / 10) (by norm_num) (by norm_num)
      (by norm_num)

end Arche.Developments.OneProof.Assignments
