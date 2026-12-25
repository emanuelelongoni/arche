import Arche.Developments.FastestKilometre.Claim2
import Arche.Developments.FastestKilometre.Claim3
import Arche.Developments.FastestKilometre.Claim4
import Arche.Developments.FastestKilometre.Claim7

set_option autoImplicit false

namespace Arche.Drills.Items.FastestKilometre

/-!
Certificates for the drills of
`library/drills/dev.ana.cont.extreme.fastest-kilometre.yaml`.

A function on a set `D` of real numbers is a function `f : ℝ → ℝ` of which only the values on `D` are
used. `HasLargest f D` says that `f` has a largest value on `D`, and `UniformOn f D` that `f` is
uniformly continuous on `D`, in the words of the reading. An option that is not certain is refuted by
its negation: it is not true for all functions that the question allows.
-/

open Set Filter Topology
open Arche.Developments.FastestKilometre
open Arche.Developments.FastestKilometre.Claim2 (HasLargest)
open Arche.Developments.FastestKilometre.Claim3 (Good)
open Arche.Developments.FastestKilometre.Claim4 (UniformOn uniformOn_iff uniformOn_Icc)

/-! ### Is there a best one? -/

/-- Drill `which-have-a-largest-value`. First the four options: no, yes, yes, no. Then the reasons.
`x ^ 2` for `-1 ≤ x < 2` is less than `4` and comes as close to `4` as one likes, and only `2` and `-2`
have the square `4`. `1 - x ^ 2` is `1` at `0` and at most `1` everywhere. `1 / x` for `x ≥ 1` is `1` at
`1` and less everywhere else. `1 / x` for `0 < x ≤ 1` has no upper bound. -/
theorem which_have_a_largest_value :
    (¬ HasLargest (fun x => x ^ 2) (Ico (-1) 2) ∧
      HasLargest (fun x => 1 - x ^ 2) (Ioo (-1) 1) ∧
      HasLargest (fun x => 1 / x) (Ici 1) ∧
      ¬ HasLargest (fun x => 1 / x) (Ioc 0 1)) ∧
    ((∀ x ∈ Ico (-1 : ℝ) 2, x ^ 2 < 4) ∧ (∀ c < (4 : ℝ), ∃ x ∈ Ico (-1 : ℝ) 2, c < x ^ 2) ∧
      ∀ x : ℝ, x ^ 2 = 4 ↔ x = 2 ∨ x = -2) ∧
    ((1 : ℝ) - 0 ^ 2 = 1 ∧ ∀ x : ℝ, 1 - x ^ 2 ≤ 1) ∧
    ((1 : ℝ) / 1 = 1 ∧ ∀ x : ℝ, 1 < x → 1 / x < 1) ∧
    (∀ c : ℝ, ∃ x ∈ Ioc (0 : ℝ) 1, c < 1 / x) := by
  have a : ∀ x ∈ Ico (-1 : ℝ) 2, x ^ 2 < 4 := fun x hx => by nlinarith [hx.1, hx.2]
  have b : ∀ c < (4 : ℝ), ∃ x ∈ Ico (-1 : ℝ) 2, c < x ^ 2 := by
    intro c hc
    rcases lt_or_ge c 0 with h | h
    · exact ⟨0, by norm_num, by linarith⟩
    · refine ⟨2 - (4 - c) / 8, ⟨by linarith, by linarith⟩, ?_⟩
      nlinarith
  have d : ∀ c : ℝ, ∃ x ∈ Ioc (0 : ℝ) 1, c < 1 / x := by
    intro c
    have p : 0 < |c| + 1 := by positivity
    refine ⟨1 / (|c| + 1), ⟨by positivity, (div_le_one p).2 (by linarith [abs_nonneg c])⟩, ?_⟩
    rw [one_div_one_div]
    linarith [le_abs_self c]
  have e : ∀ x : ℝ, 1 - x ^ 2 ≤ 1 := fun x => by linarith [sq_nonneg x]
  refine ⟨⟨?_, ⟨0, by norm_num, fun y _ => ?_⟩, ⟨1, self_mem_Ici, fun y hy => ?_⟩, ?_⟩,
    ⟨a, b, fun x => ?_⟩, ⟨by norm_num, e⟩, ⟨by norm_num, fun x hx => ?_⟩, d⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, lt⟩ := b _ (a x hx)
    exact lt.not_ge (h y hy)
  · simpa using e y
  · exact one_div_le_one_div_of_le one_pos hy
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, lt⟩ := d (1 / x)
    exact lt.not_ge (h y hy)
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
  · rw [div_lt_one (by linarith)]
    exact hx

/-- If the values `g n` pass every `n ≥ 1`, no subsequence of them converges: this is the last line of
the proof in the drill. -/
theorem values_diverge {g : ℕ → ℝ} {φ : ℕ → ℕ} (hg : ∀ n : ℕ, 1 ≤ n → (n : ℝ) < g n)
    (hφ : StrictMono φ) (l : ℝ) : ¬ Tendsto (fun k => g (φ k)) atTop (𝓝 l) := by
  refine not_tendsto_nhds_of_tendsto_atTop ?_ l
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (hg _ (hk.trans (hφ.id_le k))).le

/-- Drill `proof-without-an-end`. The function `1 / x` on `(0, 1]` is continuous and has no upper bound.
Lines 0, 1, 2 and 4 follow, for every function and every sequence that they speak of: a function without
an upper bound on a set has points with `f (x n) > n`; a sequence in `(0, 1]` has a convergent
subsequence; the limit is in `[0, 1]`; convergent values could not pass every `n`.
Line 3 does not follow. Such points `x n` exist, each has `x n < 1 / n`, and for every convergent
subsequence the limit is `0`, which is not in `(0, 1]`, and the values do not converge at all.
On an interval `[a, b]` with both ends line 3 is right. -/
theorem proof_without_an_end :
    (ContinuousOn (fun x : ℝ => 1 / x) (Ioc 0 1) ∧
      ¬ ∃ c : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, 1 / x ≤ c) ∧
    -- line 0
    (∀ (f : ℝ → ℝ) (D : Set ℝ), (¬ ∃ c : ℝ, ∀ x ∈ D, f x ≤ c) →
      ∀ n : ℕ, 1 ≤ n → ∃ x ∈ D, (n : ℝ) < f x) ∧
    -- line 1
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ Ioc (0 : ℝ) 1) →
      ∃ (l : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => x (φ k)) atTop (𝓝 l)) ∧
    -- line 2
    (∀ (x : ℕ → ℝ) (l : ℝ) (φ : ℕ → ℕ), (∀ n, x n ∈ Ioc (0 : ℝ) 1) → StrictMono φ →
      Tendsto (fun k => x (φ k)) atTop (𝓝 l) → 0 ≤ l ∧ l ≤ 1) ∧
    -- line 3 fails
    (∃ x : ℕ → ℝ, ∀ n, x n ∈ Ioc (0 : ℝ) 1 ∧ (1 ≤ n → (n : ℝ) < 1 / x n)) ∧
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ Ioc (0 : ℝ) 1) → (∀ n : ℕ, 1 ≤ n → (n : ℝ) < 1 / x n) →
      (∀ n : ℕ, 1 ≤ n → x n < 1 / n) ∧
      ∀ (l : ℝ) (φ : ℕ → ℕ), StrictMono φ → Tendsto (fun k => x (φ k)) atTop (𝓝 l) →
        l = 0 ∧ l ∉ Ioc (0 : ℝ) 1 ∧ ∀ v : ℝ, ¬ Tendsto (fun k => 1 / x (φ k)) atTop (𝓝 v)) ∧
    -- line 4
    (∀ (f : ℝ → ℝ) (x : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n : ℕ, 1 ≤ n → (n : ℝ) < f (x n)) →
      ∀ v : ℝ, ¬ Tendsto (fun k => f (x (φ k))) atTop (𝓝 v)) ∧
    -- with both ends line 3 is right
    (∀ (a b : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) (l : ℝ) (φ : ℕ → ℕ), ContinuousOn f (Icc a b) →
      (∀ n, x n ∈ Icc a b) → StrictMono φ → Tendsto (fun k => x (φ k)) atTop (𝓝 l) →
      l ∈ Icc a b ∧ Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f l))) := by
  have noBound : ¬ ∃ c : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, 1 / x ≤ c := by
    rintro ⟨c, h⟩
    obtain ⟨x, hx, lt⟩ := which_have_a_largest_value.2.2.2.2 c
    exact lt.not_ge (h x hx)
  have line0 : ∀ (f : ℝ → ℝ) (D : Set ℝ), (¬ ∃ c : ℝ, ∀ x ∈ D, f x ≤ c) →
      ∀ n : ℕ, 1 ≤ n → ∃ x ∈ D, (n : ℝ) < f x := by
    intro f D h n _
    by_contra! H
    exact h ⟨n, H⟩
  have line4 : ∀ (f : ℝ → ℝ) (x : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) < f (x n)) →
      ∀ v : ℝ, ¬ Tendsto (fun k => f (x (φ k))) atTop (𝓝 v) :=
    fun f x φ hφ h v => values_diverge (g := fun n => f (x n)) h hφ v
  refine ⟨⟨continuousOn_const.div continuousOn_id fun _ h => h.1.ne', noBound⟩, line0,
    fun x hx => ?_, fun x l φ hx _ h => ?_, ?_, fun x hx h => ?_, line4,
    fun a b f x l φ hf hx _ h => ?_⟩
  · obtain ⟨l, -, φ, hφ, h⟩ :=
      isCompact_Icc.tendsto_subseq fun n => Ioc_subset_Icc_self (hx n)
    exact ⟨l, φ, hφ, h⟩
  · exact isClosed_Icc.mem_of_tendsto h
      (Eventually.of_forall fun k => Ioc_subset_Icc_self (hx (φ k)))
  · have pick : ∀ n : ℕ, ∃ x ∈ Ioc (0 : ℝ) 1, (n : ℝ) < 1 / x := fun n =>
      which_have_a_largest_value.2.2.2.2 n
    choose x hx h using pick
    exact ⟨x, fun n => ⟨hx n, fun _ => h n⟩⟩
  · have small : ∀ n : ℕ, 1 ≤ n → x n < 1 / n := fun n hn =>
      (lt_one_div (by exact_mod_cast hn) (hx n).1).1 (h n hn)
    refine ⟨small, fun l φ hφ hl => ?_⟩
    have zero : Tendsto (fun k => x (φ k)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hφ.tendsto_atTop)
        (Eventually.of_forall fun k => (hx (φ k)).1.le) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (small _ (hk.trans (hφ.id_le k))).le
    have l0 := tendsto_nhds_unique hl zero
    exact ⟨l0, fun m => m.1.ne' l0, line4 (fun t => 1 / t) x φ hφ h⟩
  · have hl : l ∈ Icc a b :=
      isClosed_Icc.mem_of_tendsto h (Eventually.of_forall fun k => hx (φ k))
    exact ⟨hl, (hf l hl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun k => hx (φ k)⟩)⟩

/-- Drill `positive-everywhere`. For every continuous function on `[0, 1]` with positive values options
0, 1 and 2 hold: the values have a bound `c > 0` from below, `1 / f` is bounded, and `f` has a largest
value. There is a least value `m`; it is positive and `1 / f` is at most `1 / m`. Option 3 is not
certain: every constant function with a positive value is allowed, and it takes its largest value at every
point, so not at only one. -/
theorem positive_everywhere :
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) →
      (∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, c ≤ f x) ∧
      (∃ M, ∀ x ∈ Icc (0 : ℝ) 1, |1 / f x| ≤ M) ∧
      HasLargest f (Icc 0 1) ∧
      ∃ x₀ ∈ Icc (0 : ℝ) 1, 0 < f x₀ ∧
        ∀ x ∈ Icc (0 : ℝ) 1, f x₀ ≤ f x ∧ 1 / f x ≤ 1 / f x₀) ∧
    (¬ ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) →
      ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ f x) ∧
    (∀ c : ℝ, 0 < c → ContinuousOn (fun _ : ℝ => c) (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => c) y ≤ (fun _ : ℝ => c) x) := by
  refine ⟨fun f hf pos => ?_, fun h => ?_, fun c _ => ⟨continuousOn_const, fun _ _ _ _ => le_rfl⟩⟩
  · obtain ⟨top, ⟨x₀, hx₀, low⟩, -⟩ :=
      Arche.Lessons.ContinuousFunctions.Extreme.sequences zero_le_one hf
    have p := pos x₀ hx₀
    have inv : ∀ x ∈ Icc (0 : ℝ) 1, 1 / f x ≤ 1 / f x₀ := fun x hx =>
      one_div_le_one_div_of_le p (low x hx)
    refine ⟨⟨f x₀, p, low⟩, ⟨1 / f x₀, fun x hx => ?_⟩, top, x₀, hx₀, p,
      fun x hx => ⟨low x hx, inv x hx⟩⟩
    rw [abs_of_pos (one_div_pos.2 (pos x hx))]
    exact inv x hx
  · obtain ⟨x, -, u⟩ := h (fun _ => 1) continuousOn_const fun _ _ => one_pos
    have a := u 0 ⟨by norm_num, fun _ _ => le_rfl⟩
    have b := u 1 ⟨by norm_num, fun _ _ => le_rfl⟩
    rw [← b] at a
    exact zero_ne_one a

/-! ### One for all -/

/-- Option 0: for every `ε` and every point `x` there is a `δ`. -/
def Sentence0 (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ ε > 0, ∀ x ∈ D, ∃ δ > 0, ∀ y ∈ D, |y - x| < δ → |f y - f x| < ε

/-- Option 1: for every `ε` there is a `δ` for all points. -/
def Sentence1 (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, |y - x| < δ → |f y - f x| < ε

/-- Option 2: there is a `δ` for every `ε` and all points. -/
def Sentence2 (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ δ > 0, ∀ ε > 0, ∀ x ∈ D, ∀ y ∈ D, |y - x| < δ → |f y - f x| < ε

/-- Option 3: there are some `ε` and `δ`. -/
def Sentence3 (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ ε > 0, ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, |y - x| < δ → |f y - f x| < ε

theorem sentence2_iff (f : ℝ → ℝ) (D : Set ℝ) :
    Sentence2 f D ↔ ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, |y - x| < δ → f y = f x := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx y hy k => ?_⟩
    by_contra ne
    exact lt_irrefl _ (h _ (abs_pos.2 (sub_ne_zero.2 ne)) x hx y hy k)
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun ε hε x hx y hy k => ?_⟩
    rw [h x hx y hy k, sub_self, abs_zero]
    exact hε

/-- The function with a jump from `0` to `1` at the point `0` of the line. -/
noncomputable def jump (x : ℝ) : ℝ := if x < 0 then 0 else 1

/-- Drill `which-sentence`. Option 1 says that `f` is uniformly continuous on `D`, in Mathlib's
definition, for every `f` and `D`. No other option says the same. Option 0 is continuity: `1 / x` on
`(0, 1]` satisfies it and is not uniformly continuous. Option 2 says that `f` does not change over
distances less than some `δ`: it implies uniform continuity, but `x` on the line is uniformly continuous
and does not satisfy it. Option 3 holds for every bounded function and for `x` on the line; a function
with a jump satisfies it and is not even continuous. -/
theorem which_sentence :
    (∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence1 f D ↔ UniformContinuousOn f D) ∧
    (¬ (∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence0 f D ↔ UniformContinuousOn f D) ∧
      ¬ (∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence2 f D ↔ UniformContinuousOn f D) ∧
      ¬ (∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence3 f D ↔ UniformContinuousOn f D)) ∧
    ((∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence0 f D ↔ ContinuousOn f D) ∧
      Sentence0 (fun x => 1 / x) (Ioc 0 1) ∧ ¬ Sentence1 (fun x => 1 / x) (Ioc 0 1)) ∧
    ((∀ (f : ℝ → ℝ) (D : Set ℝ),
        Sentence2 f D ↔ ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, |y - x| < δ → f y = f x) ∧
      (∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence2 f D → Sentence1 f D) ∧
      Sentence1 (fun x => x) univ ∧ ¬ Sentence2 (fun x => x) univ) ∧
    ((∀ (f : ℝ → ℝ) (D : Set ℝ), (∃ M, ∀ x ∈ D, |f x| ≤ M) → Sentence3 f D) ∧
      Sentence3 (fun x => x) univ ∧
      (Sentence3 jump univ ∧ ¬ Sentence0 jump univ ∧ ¬ Sentence1 jump univ)) := by
  have s1 : ∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence1 f D ↔ UniformContinuousOn f D :=
    fun _ _ => uniformOn_iff
  have s0 : ∀ (f : ℝ → ℝ) (D : Set ℝ), Sentence0 f D ↔ ContinuousOn f D := by
    intro f D
    rw [Metric.continuousOn_iff]
    simp only [Sentence0, Real.dist_eq]
    exact ⟨fun h x hx ε hε => h ε hε x hx, fun h ε hε x hx => h x hx ε hε⟩
  obtain ⟨rc, ru⟩ := Arche.Lessons.ContinuousFunctions.Uniform.reciprocal
  have id1 : Sentence1 (fun x => x) univ := fun ε hε => ⟨ε, hε, fun _ _ _ _ h => h⟩
  have id2 : ¬ Sentence2 (fun x => x) univ := by
    rw [sentence2_iff]
    rintro ⟨δ, hδ, h⟩
    have := h 0 (mem_univ _) (δ / 2) (mem_univ _)
      (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
    linarith
  have bdd : ∀ (f : ℝ → ℝ) (D : Set ℝ), (∃ M, ∀ x ∈ D, |f x| ≤ M) → Sentence3 f D := by
    rintro f D ⟨M, h⟩
    refine ⟨2 * |M| + 1, by positivity, 1, one_pos, fun x hx y hy _ => ?_⟩
    linarith [abs_sub (f y) (f x), h x hx, h y hy, le_abs_self M]
  have j3 : Sentence3 jump univ := bdd _ _ ⟨1, fun x _ => by unfold jump; split_ifs <;> simp⟩
  have j0 : ¬ Sentence0 jump univ := by
    intro h
    obtain ⟨δ, hδ, H⟩ := h 1 one_pos 0 (mem_univ _)
    have := H (-(δ / 2)) (mem_univ _)
      (by rw [sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [jump, jump, ite_eq_left (by linarith), ite_eq_right (lt_irrefl _)] at this
    norm_num at this
  have ju : ¬ UniformContinuousOn jump univ := fun h => j0 ((s0 _ _).2 h.continuousOn)
  refine ⟨s1, ⟨fun h => ru ((h _ _).1 ((s0 _ _).2 rc)), fun h => id2 ((h _ _).2 ((s1 _ _).1 id1)),
    fun h => ju ((h _ _).1 j3)⟩, ⟨s0, (s0 _ _).2 rc, fun h => ru ((s1 _ _).1 h)⟩,
    ⟨sentence2_iff, fun f D ⟨δ, hδ, h⟩ ε hε => ⟨δ, hδ, h ε hε⟩, id1, id2⟩, bdd, ?_, j3, j0,
    fun h => ju ((s1 _ _).1 h)⟩
  exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ h => h⟩

/-- Drill `how-far-from-x`. `Good x d` says that `|1 / y - 1 / x| < 1` for all `y` with `0 < y ≤ 1` and
`|y - x| < d`. The largest such `d` is `1 / k` for exactly one whole number `k`, namely `2`, `6` and `110`
for `x = 1`, `1 / 2` and `1 / 10`. For every `x` in `(0, 1]` it is `x ^ 2 / (1 + x)`, the distance from
`x` to the point `x / (1 + x)`, which is the only one where the value is larger by `1`. The value changes
more to the left than to the right at the same distance, and to the right one may go at least as far. No
single `δ > 0` is good for all `x`. -/
theorem how_far_from_x :
    ((∀ k : ℕ, IsGreatest {d | Good 1 d} (1 / k) ↔ k = 2) ∧
      (∀ k : ℕ, IsGreatest {d | Good (1 / 2) d} (1 / k) ↔ k = 6) ∧
      (∀ k : ℕ, IsGreatest {d | Good (1 / 10) d} (1 / k) ↔ k = 110)) ∧
    (∀ x : ℝ, 0 < x → x ≤ 1 →
      IsGreatest {d | Good x d} (x ^ 2 / (1 + x)) ∧
      (0 < x / (1 + x) ∧ x / (1 + x) ≤ 1 ∧ x - x / (1 + x) = x ^ 2 / (1 + x)) ∧
      (∀ y : ℝ, 1 / y = 1 / x + 1 ↔ y = x / (1 + x)) ∧
      (∀ h : ℝ, 0 < h → h < x → 1 / x - 1 / (x + h) < 1 / (x - h) - 1 / x) ∧
      ∀ y : ℝ, x ≤ y → y - x ≤ x ^ 2 / (1 + x) → |1 / y - 1 / x| < 1) ∧
    ¬ ∃ δ > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → Good x δ := by
  have key : ∀ (x : ℝ) (m : ℕ), 0 < x → x ^ 2 / (1 + x) = 1 / m →
      ∀ k : ℕ, IsGreatest {d | Good x d} (1 / k) ↔ k = m := by
    intro x m h0 e k
    have g := Claim3.greatest h0
    rw [e] at g
    constructor
    · intro h
      have := h.unique g
      rw [one_div, one_div, inv_inj] at this
      exact_mod_cast this
    · rintro rfl
      exact g
  refine ⟨⟨key 1 2 (by norm_num) (by norm_num), key _ 6 (by norm_num) (by norm_num),
    key _ 110 (by norm_num) (by norm_num)⟩, fun x h0 _ => ?_, ?_⟩
  · obtain ⟨p0, p1, pd, pv⟩ := Claim3.left_point h0
    refine ⟨Claim3.greatest h0, ⟨p0, p1, pd⟩, fun y => ⟨fun h => ?_, fun h => h ▸ pv⟩,
      fun h hh hx => ?_, fun y => Claim3.right_side h0⟩
    · rw [← pv, one_div, one_div, inv_inj] at h
      exact h
    · have a : 0 < x - h := by linarith
      have b : 0 < x + h := by linarith
      have : (1 / (x - h) - 1 / x) - (1 / x - 1 / (x + h)) = 2 * h ^ 2 / (x * (x - h) * (x + h)) := by
        field_simp
        ring
      have : 0 < 2 * h ^ 2 / (x * (x - h) * (x + h)) := by positivity
      linarith
  · rintro ⟨δ, hδ, h⟩
    have m0 : 0 < min 1 (δ / 2) := lt_min one_pos (by linarith)
    have a := (Claim3.good_iff m0 δ).1 (h _ m0 (min_le_left _ _))
    have b := min_le_right 1 (δ / 2)
    rw [le_div_iff₀ (by linarith)] at a
    have c := min_le_left 1 (δ / 2)
    nlinarith

/-- Drill `which-are-uniform`. First the five options: yes, no, no, yes, yes. Then the reasons. For `x`
on the line `δ = ε` will do. The numbers `n` and `n + 1 / n` have squares that differ by more than `2`.
The values of `sin (1 / x)` are `1` and `-1` at points as close to each other as one likes. `√x` is
continuous on `[0, 1]`, every continuous function on a closed interval is uniformly continuous, and near
`0` the function is as steep as one likes. `x ^ 2` is uniformly continuous on `[0, 1]`, hence on the part
`(0, 1)`. -/
theorem which_are_uniform :
    (UniformOn (fun x => x) univ ∧
      ¬ UniformOn (fun x => x ^ 2) univ ∧
      ¬ UniformOn (fun x => Real.sin (1 / x)) (Ioc 0 1) ∧
      UniformOn (fun x => √x) (Icc 0 1) ∧
      UniformOn (fun x => x ^ 2) (Ioo 0 1)) ∧
    (∀ ε > 0, ∀ x y : ℝ, |y - x| < ε → |(fun t => t) y - (fun t => t) x| < ε) ∧
    (∀ n : ℕ, 1 ≤ n → 2 < ((n : ℝ) + 1 / n) ^ 2 - (n : ℝ) ^ 2) ∧
    (∀ δ > 0, ∃ x ∈ Ioc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1,
      |y - x| < δ ∧ Real.sin (1 / x) = 1 ∧ Real.sin (1 / y) = -1) ∧
    (ContinuousOn (fun x => √x) (Icc 0 1) ∧
      (∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) → UniformOn f (Icc a b)) ∧
      ∀ M r : ℝ, 0 < r → ∃ x, 0 < x ∧ x ≤ r ∧ M * |x - 0| < |√x - √0|) ∧
    UniformOn (fun x => x ^ 2) (Icc 0 1) := by
  have sq : ∀ n : ℕ, 1 ≤ n → 2 < ((n : ℝ) + 1 / n) ^ 2 - (n : ℝ) ^ 2 := by
    intro n hn
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    have : ((n : ℝ) + 1 / n) ^ 2 - (n : ℝ) ^ 2 = 2 + (1 / n) ^ 2 := by
      field_simp
      ring
    rw [this]
    linarith [show (0 : ℝ) < (1 / n) ^ 2 by positivity]
  have closed : UniformOn (fun x => x ^ 2) (Icc 0 1) :=
    uniformOn_Icc zero_le_one (continuous_pow 2).continuousOn
  refine ⟨⟨fun ε hε => ⟨ε, hε, fun _ _ _ _ h => h⟩, fun h => ?_, Claim7.sine_not_uniform,
    uniformOn_Icc zero_le_one Real.continuous_sqrt.continuousOn, fun ε hε => ?_⟩,
    fun _ _ _ _ h => h, sq, fun δ hδ => Claim7.sine_pairs hδ,
    ⟨Real.continuous_sqrt.continuousOn, fun _ _ _ => uniformOn_Icc, Claim4.sqrt_steep⟩, closed⟩
  · obtain ⟨δ, hδ, H⟩ := h 2 two_pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have a := H (n + 1 : ℕ) (mem_univ _) ((n + 1 : ℕ) + 1 / (n + 1 : ℕ)) (mem_univ _)
      (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; push_cast; exact hn)
    exact (lt_of_lt_of_le (sq (n + 1) (by omega)) (le_abs_self _)).not_gt a
  · obtain ⟨δ, hδ, H⟩ := closed ε hε
    exact ⟨δ, hδ, fun x hx y hy =>
      H x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)⟩

/-- Drill `a-number-below-all`. No. The numbers `δ x = x` for `x > 0` and `δ 0 = 1` are positive, and
every positive number is larger than one of them. For finitely many positive numbers half of the smallest
is below all. -/
theorem a_number_below_all :
    (¬ ∀ δ : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, 0 < δ x) → ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, c < δ x) ∧
    (∀ δ : ℝ → ℝ, δ 0 = 1 → (∀ x, 0 < x → δ x = x) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < δ x) ∧ ∀ c > 0, ∃ x ∈ Icc (0 : ℝ) 1, δ x < c) ∧
    (∀ (s : Finset ℝ) (hs : s.Nonempty), (∀ d ∈ s, 0 < d) →
      0 < s.min' hs / 2 ∧ ∀ d ∈ s, s.min' hs / 2 < d) := by
  have ex : ∀ δ : ℝ → ℝ, δ 0 = 1 → (∀ x, 0 < x → δ x = x) →
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < δ x) ∧ ∀ c > 0, ∃ x ∈ Icc (0 : ℝ) 1, δ x < c := by
    intro δ h0 h
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · rcases hx.1.eq_or_lt with rfl | p
      · rw [h0]; exact one_pos
      · rw [h x p]; exact p
    · have p : 0 < min 1 (c / 2) := lt_min one_pos (by linarith)
      refine ⟨_, ⟨p.le, min_le_left _ _⟩, ?_⟩
      rw [h _ p]
      linarith [min_le_right 1 (c / 2)]
  refine ⟨fun H => ?_, ex, fun s hs pos => ?_⟩
  · obtain ⟨p, small⟩ := ex (fun x => if x = 0 then 1 else x) (ite_eq_left rfl)
      fun x hx => ite_eq_right hx.ne'
    obtain ⟨c, hc, h⟩ := H _ p
    obtain ⟨x, hx, lt⟩ := small c hc
    exact lt.not_gt (h x hx)
  · have p := pos _ (s.min'_mem hs)
    exact ⟨by linarith, fun d hd => by linarith [s.min'_le d hd]⟩

end Arche.Drills.Items.FastestKilometre
