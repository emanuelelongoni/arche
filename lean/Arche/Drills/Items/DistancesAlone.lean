import Arche.Developments.DistancesAlone.Claim12
import Arche.Lessons.First.W5Near.Maps
import Arche.Lessons.First.W5Near.PowersOfTwo
import Arche.Lessons.First.W5Near.SameLimits

set_option autoImplicit false

namespace Arche.Drills.Items.DistancesAlone

/-!
Certificates for the drills of `library/drills/dev.ana.near.limits.distances-alone.yaml`.

A distance on a set `X` is a function `X → X → ℝ` with the laws `IsDistance`. The halving distance on
the integers is `d` from `PowersOfTwo`; `halving_distance_eq` says that it is the one described in the
drills. `Lim` and `IsCauchy` are convergence and Cauchy sequences for a given distance, from
`SameLimits`, and `line` is the usual distance on the real numbers. Sequences are numbered from `0`,
so `n + 1` stands for the `n` of a drill that begins with `1`.
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo
open Arche.Lessons.First.W5Near.SameLimits
  (IsDistance ball Lim IsCauchy AgreeOnLimits cut cut_distance lim_iff line line_distance)
open Arche.Lessons.First.W5Near.Maps
  (HalfOpen recip unitFrac recip_continuous recip_unitFrac cauchy_not_kept)

/-! ### Halvings -/

/-- `n` can be halved exactly `v` times before it becomes odd: `n` is `2 ⋯ 2 · k` with `v` factors `2`
and an odd number `k`. -/
def Halvings (n : ℤ) (v : ℕ) : Prop := ∃ k : ℤ, Odd k ∧ n = 2 ^ v * k

/-- If `n` can be halved exactly `v` times, its size is `1/2^v`. -/
theorem Halvings.size_eq {n : ℤ} {v : ℕ} (h : Halvings n v) : size n = (2 ^ v)⁻¹ := by
  obtain ⟨k, hk, rfl⟩ := h
  refine Lessons.First.W5Near.PowersOfTwo.size_eq (dvd_mul_right _ _) fun hd => ?_
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity)] at hd
  exact (Int.not_even_iff_odd.2 hk) (even_iff_two_dvd.2 hd)

/-- Every integer except `0` can be halved exactly `v` times for one and only one `v`. -/
theorem halvings_unique {n : ℤ} (hn : n ≠ 0) : ∃! v, Halvings n v := by
  obtain ⟨k, hk⟩ := (dvd_iff_le hn _).2 le_rfl
  refine ⟨padicValInt 2 n, ⟨k, ?_, hk⟩, fun w hw => ?_⟩
  · rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    rintro ⟨j, rfl⟩
    have := (dvd_iff_le hn (padicValInt 2 n + 1)).1 ⟨j, by rw [pow_succ, mul_assoc]; exact hk⟩
    omega
  · have h := hw.size_eq
    rw [size_of_ne hn, inv_inj] at h
    exact (pow_right_injective₀ (by norm_num) (by norm_num) h).symm

/-- `d` is the halving distance of the drills: `1/2^v` if the difference can be halved exactly `v`
times, and `0` from a number to itself. -/
theorem halving_distance_eq :
    (∀ (m n : ℤ) (v : ℕ), Halvings (m - n) v → d m n = 1 / 2 ^ v) ∧ (∀ n, d n n = 0) ∧
    ∀ m n : ℤ, m ≠ n → ∃! v, Halvings (m - n) v :=
  ⟨fun _ _ _ h => by rw [d, h.size_eq, one_div], fun n => (d_eq_zero n n).2 rfl,
    fun _ _ h => halvings_unique (sub_ne_zero.2 h)⟩

/-- The halving distance obeys the laws. -/
theorem halving_distance : IsDistance d where
  nonneg _ _ := size_nonneg _
  zero_iff := d_eq_zero
  symm := d_symm
  triangle := d_triangle

/-- Closer than `1/2^k` means that the difference can be halved at least `k + 1` times. -/
theorem d_lt_iff (m n : ℤ) (k : ℕ) : d m n < (2 ^ k)⁻¹ ↔ (2 : ℤ) ^ (k + 1) ∣ m - n := by
  constructor
  · intro h
    by_cases hn : m - n = 0
    · rw [hn]; exact dvd_zero _
    · rw [d, size_of_ne hn, inv_lt_inv₀ (by positivity) (by positivity)] at h
      exact (dvd_iff_le hn _).2 ((pow_lt_pow_iff_right₀ one_lt_two).1 h)
  · intro h
    refine ((size_le_iff _ _).2 h).trans_lt ?_
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    exact pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k)

/-- Drill `dev.ana.near.limits.distances-alone/how-often`. The differences `8`, `1`, `16` can be halved
exactly `3`, `0`, `4` times, in whichever order the difference is taken, and these numbers are the only
ones. `-4` and `12` are closer to each other than `3` and `11`. `5` and `6` have the distance `1`, and no
two integers are farther apart. -/
theorem how_often :
    ((∀ v, Halvings (11 - 3) v ↔ v = 3) ∧ (∀ v, Halvings (6 - 5) v ↔ v = 0) ∧
      (∀ v, Halvings (12 - (-4)) v ↔ v = 4)) ∧
    (∀ (n : ℤ) (v : ℕ), Halvings (-n) v ↔ Halvings n v) ∧
    ((11 - 3 : ℤ) = 2 * 2 * 2 ∧ (6 - 5 : ℤ) = 1 ∧ (12 - (-4) : ℤ) = 2 * 2 * 2 * 2) ∧
    d (-4) 12 < d 3 11 ∧ d 5 6 = 1 ∧ ∀ m n, d m n ≤ 1 := by
  have key : ∀ {n : ℤ} {v : ℕ}, n ≠ 0 → Halvings n v → ∀ w, Halvings n w ↔ w = v :=
    fun hn h w => ⟨fun hw => (halvings_unique hn).unique hw h, fun e => e ▸ h⟩
  have neg : ∀ (n : ℤ) (v : ℕ), Halvings n v → Halvings (-n) v := by
    rintro n v ⟨k, hk, rfl⟩
    exact ⟨-k, hk.neg, by ring⟩
  refine ⟨⟨key (by norm_num) ⟨1, odd_one, by norm_num⟩, key (by norm_num) ⟨1, odd_one, by norm_num⟩,
    key (by norm_num) ⟨1, odd_one, by norm_num⟩⟩,
    fun n v => ⟨fun h => neg_neg n ▸ neg _ _ h, neg n v⟩, by norm_num, ?_, ?_, fun m n => ?_⟩
  · rw [halving_distance_eq.1 (-4) 12 4 ⟨-1, by decide, by norm_num⟩,
      halving_distance_eq.1 3 11 3 ⟨-1, by decide, by norm_num⟩]
    norm_num
  · rw [halving_distance_eq.1 5 6 0 ⟨-1, by decide, by norm_num⟩]
    norm_num
  · have := (size_le_iff (m - n) 0).2 (by simp)
    simpa [d] using this

/-- Drill `dev.ana.near.limits.distances-alone/nearest-to-three`. The differences from `3` are `1`, `-8`,
`32`, `1000`; they can be halved exactly `0`, `3`, `5`, `3` times, with `1000 = 8 · 125`. So `35` is
strictly closer to `3` than each of the other three numbers. -/
theorem nearest_to_three :
    (d 35 3 < d 4 3 ∧ d 35 3 < d (-5) 3 ∧ d 35 3 < d 1003 3) ∧
    ((4 - 3 : ℤ) = 1 ∧ (-5 - 3 : ℤ) = -8 ∧ (35 - 3 : ℤ) = 32 ∧ (1003 - 3 : ℤ) = 1000) ∧
    (Halvings (4 - 3) 0 ∧ Halvings (-5 - 3) 3 ∧ Halvings (35 - 3) 5 ∧ Halvings (1003 - 3) 3) ∧
    ((1000 : ℤ) = 8 * 125 ∧ Odd (125 : ℤ)) := by
  have h0 : Halvings (4 - 3) 0 := ⟨1, odd_one, by norm_num⟩
  have h1 : Halvings (-5 - 3) 3 := ⟨-1, by decide, by norm_num⟩
  have h2 : Halvings (35 - 3) 5 := ⟨1, odd_one, by norm_num⟩
  have h3 : Halvings (1003 - 3) 3 := ⟨125, by decide, by norm_num⟩
  refine ⟨?_, by norm_num, ⟨h0, h1, h2, h3⟩, by norm_num, by decide⟩
  rw [halving_distance_eq.1 _ _ _ h0, halving_distance_eq.1 _ _ _ h1,
    halving_distance_eq.1 _ _ _ h2, halving_distance_eq.1 _ _ _ h3]
  norm_num

/-! ### Is it a distance? -/

/-- The usual distance after an injective map to the real numbers is a distance. -/
theorem distance_of_injective {X : Type*} {g : X → ℝ} (hg : Function.Injective g) :
    IsDistance fun x y => |g x - g y| where
  nonneg _ _ := abs_nonneg _
  zero_iff _ _ := (abs_eq_zero.trans sub_eq_zero).trans hg.eq_iff
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem cube_injective : Function.Injective fun x : ℝ => x ^ 3 :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective

/-- `a + b ≤ (√a + √b)²`. -/
theorem add_le_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a + b ≤ (√a + √b) ^ 2 := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Drill `dev.ana.near.limits.distances-alone/which-are-distances`. On the real numbers `√|x - y|` and
`|x³ - y³|` obey all laws of a distance; `(x - y)²` and `|x² - y²|` do not. The square breaks the
triangle inequality at `0`, `1`, `2`, and `|x² - y²|` gives `1` and `-1` the distance `0`. For the root,
`|x - z| ≤ a + b ≤ (√a + √b)²` with `a = |x - y|` and `b = |y - z|`. -/
theorem which_are_distances :
    ((IsDistance fun x y : ℝ => √|x - y|) ∧ (¬ IsDistance fun x y : ℝ => (x - y) ^ 2) ∧
      (¬ IsDistance fun x y : ℝ => |x ^ 2 - y ^ 2|) ∧ IsDistance fun x y : ℝ => |x ^ 3 - y ^ 3|) ∧
    (∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| ∧
      |x - y| + |y - z| ≤ (√|x - y| + √|y - z|) ^ 2) ∧
    ((0 - 2 : ℝ) ^ 2 = 4 ∧ (0 - 1 : ℝ) ^ 2 + (1 - 2) ^ 2 = 1 + 1 ∧ ¬ (4 : ℝ) ≤ 1 + 1) ∧
    (|(1 : ℝ) ^ 2 - (-1) ^ 2| = 0 ∧ (1 : ℝ) ≠ -1) ∧
    (∀ x y : ℝ, x ≠ y → x ^ 3 ≠ y ^ 3) := by
  have root : ∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| ∧
      |x - y| + |y - z| ≤ (√|x - y| + √|y - z|) ^ 2 := fun x y z =>
    ⟨abs_sub_le _ _ _, add_le_sq (abs_nonneg _) (abs_nonneg _)⟩
  refine ⟨⟨⟨fun _ _ => Real.sqrt_nonneg _, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩,
    fun h => ?_, fun h => ?_, distance_of_injective cube_injective⟩, root, by norm_num, by norm_num,
    fun _ _ h => cube_injective.ne h⟩
  · rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero, sub_eq_zero]
  · rw [abs_sub_comm]
  · exact Real.sqrt_le_iff.2 ⟨by positivity, (root x y z).1.trans (root x y z).2⟩
  · have := h.triangle 0 1 2
    norm_num at this
  · have := (h.zero_iff 1 (-1)).1 (by norm_num)
    norm_num at this

/-- `Drive street x y t` says that one can drive from `x` to `y` in the time `t`, along streets one
after the other. `street x a s` says that a street leads from `x` to `a` and takes the time `s`. Staying
takes the time `0`. -/
inductive Drive {X : Type*} (street : X → X → ℝ → Prop) : X → X → ℝ → Prop
  | stay (x : X) : Drive street x x 0
  | go {x a y : X} {s t : ℝ} : street x a s → Drive street a y t → Drive street x y (s + t)

/-- Two drives one after the other are a drive. -/
theorem Drive.trans {X : Type*} {street : X → X → ℝ → Prop} {x a y : X} {s t : ℝ}
    (h : Drive street x a s) (h' : Drive street a y t) : Drive street x y (s + t) := by
  induction h with
  | stay => rwa [zero_add]
  | go h1 _ ih => rw [add_assoc]; exact .go h1 (ih h')

theorem Drive.nonneg {X : Type*} {street : X → X → ℝ → Prop} (h0 : ∀ x y t, street x y t → 0 ≤ t)
    {x y : X} {t : ℝ} (h : Drive street x y t) : 0 ≤ t := by
  induction h with
  | stay => exact le_rfl
  | go h1 _ ih => exact add_nonneg (h0 _ _ _ h1) ih

/-- The town of the drill. No street takes a negative time, `time x y` is the shortest time of a drive
from `x` to `y` (so there is such a drive), and between different crossings it is not `0`. A street may
lead from `x` to `y` and none from `y` to `x`. -/
structure Town {X : Type*} (street : X → X → ℝ → Prop) (time : X → X → ℝ) : Prop where
  street_nonneg : ∀ x y t, street x y t → 0 ≤ t
  shortest : ∀ x y, IsLeast {t | Drive street x y t} (time x y)
  ne_zero : ∀ x y, x ≠ y → time x y ≠ 0

/-- Three crossings `0`, `1`, `2`, with streets from `0` to `1`, from `1` to `2` and from `2` to `0` only,
of one minute each. -/
def roundabout (x y : Fin 3) (t : ℝ) : Prop := y = x + 1 ∧ t = 1

/-- The shortest times on the roundabout. -/
def roundTime (x y : Fin 3) : ℝ := ((y - x : Fin 3).val : ℝ)

theorem roundabout_town : Town roundabout roundTime where
  street_nonneg := by rintro x y t ⟨_, rfl⟩; exact zero_le_one
  ne_zero x y h := by
    have : (y - x : Fin 3).val ≠ 0 := by revert x y; decide
    exact Nat.cast_ne_zero.2 this
  shortest x y := by
    have walk : ∀ (k : ℕ) (x : Fin 3), Drive roundabout x (x + Fin.ofNat 3 k) k := by
      intro k
      induction k with
      | zero => intro x; simpa using Drive.stay (street := roundabout) x
      | succ k ih =>
        intro x
        have e : x + Fin.ofNat 3 (k + 1) = x + 1 + Fin.ofNat 3 k := by
          ext; simp [Fin.val_add]; omega
        rw [e, Nat.cast_succ, add_comm (k : ℝ)]
        exact .go ⟨rfl, rfl⟩ (ih (x + 1))
    constructor
    · have e : x + Fin.ofNat 3 (y - x : Fin 3).val = y := by revert x y; decide
      have := walk (y - x : Fin 3).val x
      rwa [e] at this
    · intro t ht
      change Drive roundabout x y t at ht
      induction ht with
      | stay x => simp [roundTime]
      | @go x a y s t h _ ih =>
        obtain ⟨rfl, rfl⟩ := h
        have : (y - x : Fin 3).val ≤ 1 + (y - (x + 1) : Fin 3).val := by
          clear ih; clear * -; revert x y; decide
        have : roundTime x y ≤ 1 + roundTime (x + 1) y := by
          unfold roundTime; exact_mod_cast this
        linarith

/-- Drill `dev.ana.near.limits.distances-alone/one-way-streets`. In every such town the shortest time is
`0` exactly from a crossing to itself (option 0), and the triangle inequality holds (option 2), because
two drives one after the other are a drive. The symmetry (option 1) fails in some town, so "none of
them" (option 3) is wrong: on the roundabout with the streets `0 → 1 → 2 → 0` the time from `0` to `2` is
`2` and the time from `2` to `0` is `1`. -/
theorem one_way_streets :
    (∀ (X : Type*) (street : X → X → ℝ → Prop) (time : X → X → ℝ), Town street time →
      (∀ x y, 0 ≤ time x y) ∧ (∀ x y, time x y = 0 ↔ x = y) ∧
      ∀ x a y, time x y ≤ time x a + time a y) ∧
    (Town roundabout roundTime ∧ roundTime 0 2 = 2 ∧ roundTime 2 0 = 1) ∧
    ¬ ∀ (X : Type) (street : X → X → ℝ → Prop) (time : X → X → ℝ), Town street time →
      ∀ x y, time x y = time y x := by
  have h1 : roundTime 0 2 = 2 := by
    have : (2 - 0 : Fin 3).val = 2 := by decide
    simp [roundTime]
  have h2 : roundTime 2 0 = 1 := by
    have : (0 - 2 : Fin 3).val = 1 := by decide
    rw [roundTime, this, Nat.cast_one]
  refine ⟨fun X street time h => ?_, ⟨roundabout_town, h1, h2⟩, fun h => ?_⟩
  · have pos : ∀ x y, 0 ≤ time x y := fun x y => (h.shortest x y).1.nonneg h.street_nonneg
    refine ⟨pos, fun x y => ⟨fun e => ?_, ?_⟩, fun x a y => ?_⟩
    · by_contra hne
      exact h.ne_zero x y hne e
    · rintro rfl
      exact le_antisymm ((h.shortest x x).2 (.stay x)) (pos x x)
    · exact (h.shortest x y).2 ((h.shortest x a).1.trans (h.shortest a y).1)
  · have := h _ _ _ roundabout_town 0 2
    rw [h1, h2] at this
    norm_num at this

/-! ### A ball of numbers -/

/-- Drill `dev.ana.near.limits.distances-alone/which-ball`. The integers closer to `1` than `½` are the
numbers `1 + 4k`, that is `…, -7, -3, 1, 5, 9, …` (option 2). They are not `1` alone, not all odd numbers
and not the multiples of `4`. Every distance is `0` or one of `1, ½, ¼, …`; less than `½` means `¼` or less,
and that the difference is a multiple of `4`. The distance of `1` and `3` is `½`. -/
theorem which_ball :
    (ball d 1 (1 / 2) ≠ {1} ∧ ball d 1 (1 / 2) ≠ {n | Odd n} ∧
      ball d 1 (1 / 2) = {n | ∃ k, n = 1 + 4 * k} ∧ ball d 1 (1 / 2) ≠ {n | 4 ∣ n}) ∧
    (∀ m n, d m n = 0 ∨ ∃ v : ℕ, d m n = 1 / 2 ^ v) ∧
    (∀ m n, (d m n < 1 / 2 ↔ d m n ≤ 1 / 4) ∧ (d m n < 1 / 2 ↔ 4 ∣ m - n)) ∧
    ((5 : ℤ) ∈ ball d 1 (1 / 2) ∧ d 3 1 = 1 / 2 ∧ d 1 1 = 0 ∧ ¬ (4 : ℤ) ∣ 1) := by
  have key : ∀ m n, d m n < 1 / 2 ↔ 4 ∣ m - n := fun m n => by
    have := d_lt_iff m n 1
    norm_num at this ⊢
    exact this
  have quarter : ∀ m n, d m n ≤ 1 / 4 ↔ 4 ∣ m - n := fun m n => by
    have := size_le_iff (m - n) 2
    norm_num at this ⊢
    exact this
  have five : (5 : ℤ) ∈ ball d 1 (1 / 2) := (key 5 1).2 (by norm_num)
  have three : d 3 1 = 1 / 2 := by
    rw [halving_distance_eq.1 3 1 1 ⟨1, odd_one, by norm_num⟩, pow_one]
  have one : (1 : ℤ) ∈ ball d 1 (1 / 2) := (key 1 1).2 (by norm_num)
  refine ⟨⟨fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩, fun m n => ?_,
    fun m n => ⟨(key m n).trans (quarter m n).symm, key m n⟩, five, three,
    halving_distance_eq.2.1 1, by norm_num⟩
  · rw [h] at five
    norm_num at five
  · have h3 : (3 : ℤ) ∈ ball d 1 (1 / 2) := by rw [h]; exact (by decide : Odd (3 : ℤ))
    have : d 3 1 < 1 / 2 := h3
    exact this.ne three
  · ext n
    refine (key n 1).trans ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
  · rw [h] at one
    have : (4 : ℤ) ∣ 1 := one
    norm_num at this
  · by_cases h : m = n
    · exact .inl ((d_eq_zero m n).2 h)
    · obtain ⟨v, hv, _⟩ := halving_distance_eq.2.2 m n h
      exact .inr ⟨v, halving_distance_eq.1 m n v hv⟩

/-! ### Settling and arriving -/

section General

variable {X Y : Type*} {δ : X → X → ℝ} {δ' : Y → Y → ℝ}

/-- For every distance a sequence has at most one limit. -/
theorem lim_unique (h : IsDistance δ) {x : ℕ → X} {p q : X} (hp : Lim δ x p) (hq : Lim δ x q) :
    p = q := by
  have hs : Tendsto (fun n => δ (x n) p + δ (x n) q) atTop (𝓝 0) := by simpa using hp.add hq
  have h0 : δ p q ≤ 0 := ge_of_tendsto' hs fun n => by
    have := h.triangle p (x n) q
    rwa [h.symm p (x n)] at this
  exact (h.zero_iff p q).1 (le_antisymm h0 (h.nonneg p q))

/-- For every distance a convergent sequence is a Cauchy sequence. -/
theorem cauchy_of_lim (h : IsDistance δ) {x : ℕ → X} {p : X} (hp : Lim δ x p) : IsCauchy δ x := by
  intro ε hε
  obtain ⟨N, hN⟩ := (lim_iff h).1 hp (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 : δ (x m) p < ε / 2 := hN m hm
  have h2 : δ (x n) p < ε / 2 := hN n hn
  have h3 := h.triangle (x m) p (x n)
  rw [h.symm p] at h3
  linarith

end General

/-- Below every `ε > 0` there is some `1/2^k`. -/
theorem exists_half_pow {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ((2 : ℝ) ^ k)⁻¹ < ε :=
  ((inv_pow_lim (b := 2) (by norm_num)).eventually_lt_const hε).exists

/-- `xₙ → p` for the halving distance: the difference can be halved more and more often. -/
theorem lim_iff_dvd {x : ℕ → ℤ} {p : ℤ} :
    Lim d x p ↔ ∀ k : ℕ, ∃ N, ∀ n ≥ N, (2 : ℤ) ^ k ∣ x n - p := by
  rw [lim_iff halving_distance]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (2 ^ k)⁻¹ (by positivity)
    exact ⟨N, fun n hn => (size_le_iff _ k).1 (le_of_lt (hN n hn))⟩
  · intro h r hr
    obtain ⟨k, hk⟩ := exists_half_pow hr
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => ((size_le_iff _ k).2 (hN n hn)).trans_lt hk⟩

/-- For the halving distance it is enough to look at neighbours: a sequence is a Cauchy sequence exactly
when the distances of neighbouring terms tend to `0`. -/
theorem cauchy_iff_neighbours (x : ℕ → ℤ) :
    IsCauchy d x ↔ Tendsto (fun n => d (x (n + 1)) (x n)) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (halving_distance.nonneg _ _)]
    exact hN (n + 1) (by omega) n hn
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const hε)
    have far : ∀ m ≥ N, d (x m) (x N) < ε := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rwa [halving_distance_eq.2.1]
      | succ m hm ih => exact (d_max _ (x m) _).trans_lt (max_lt (hN m hm) ih)
    refine ⟨N, fun m hm n hn => (d_max _ (x N) _).trans_lt (max_lt (far m hm) ?_)⟩
    rw [d_symm]
    exact far n hn

/-- Multiplying by a fixed integer keeps limits, because the product can be halved at least as often. -/
theorem lim_const_mul {x : ℕ → ℤ} {p : ℤ} (c : ℤ) (h : Lim d x p) :
    Lim d (fun n => c * x n) (c * p) := by
  rw [lim_iff_dvd] at h ⊢
  intro k
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [← mul_sub]; exact (hN n hn).mul_left c⟩

/-- A sequence whose neighbours always have the same distance `c > 0` is no Cauchy sequence. -/
theorem not_cauchy_of_neighbours {x : ℕ → ℤ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, d (x (n + 1)) (x n) = c) : ¬ IsCauchy d x := by
  rw [cauchy_iff_neighbours]
  simp only [h]
  intro ht
  exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Drill `dev.ana.near.limits.distances-alone/which-converge`. For the halving distance `n!` converges
to `0` and `10^n + 7` converges to `7`; `3^n` and `1, 2, 3, …` converge to no integer and are not even
Cauchy sequences. The difference `10^n` can be halved exactly `n` times. Neighbouring powers of three
differ by `2 · 3^n`, which can be halved exactly once, so their distance is `½`; neighbours in
`1, 2, 3, …` have the distance `1`. The last part is the advice of the pile: for this distance the
neighbours decide whether a sequence is a Cauchy sequence. -/
theorem which_converge :
    ((∃ p, Lim d (fun n => ((n + 1).factorial : ℤ)) p) ∧ (¬ ∃ p, Lim d (fun n => 3 ^ (n + 1)) p) ∧
      (∃ p, Lim d (fun n => 10 ^ (n + 1) + 7) p) ∧ ¬ ∃ p, Lim d (fun n => (n : ℤ) + 1) p) ∧
    (Lim d (fun n => ((n + 1).factorial : ℤ)) 0 ∧ Lim d (fun n => 10 ^ (n + 1) + 7) 7) ∧
    (¬ IsCauchy d (fun n => 3 ^ (n + 1)) ∧ ¬ IsCauchy d fun n => (n : ℤ) + 1) ∧
    (∀ n : ℕ, (10 ^ n + 7 - 7 : ℤ) = 10 ^ n ∧ Halvings (10 ^ n) n) ∧
    (∀ n : ℕ, (3 ^ (n + 1) - 3 ^ n : ℤ) = 2 * 3 ^ n ∧ Halvings (2 * 3 ^ n) 1 ∧
      d (3 ^ (n + 1)) (3 ^ n) = 1 / 2) ∧
    (∀ n : ℤ, d (n + 1) n = 1) ∧
    (∀ x : ℕ → ℤ, IsCauchy d x ↔ Tendsto (fun n => d (x (n + 1)) (x n)) atTop (𝓝 0)) := by
  have fact : Lim d (fun n => ((n + 1).factorial : ℤ)) 0 := by
    refine lim_iff_dvd.2 fun k => ⟨2 ^ k, fun n hn => ?_⟩
    rw [sub_zero]
    exact_mod_cast Nat.dvd_factorial (by positivity) (hn.trans (Nat.le_succ n))
  have ten : ∀ n : ℕ, Halvings (10 ^ n) n := fun n =>
    ⟨5 ^ n, (by decide : Odd (5 : ℤ)).pow, by rw [← mul_pow]; norm_num⟩
  have seven : Lim d (fun n => 10 ^ (n + 1) + 7) 7 := by
    refine lim_iff_dvd.2 fun k => ⟨k, fun n hn => ?_⟩
    rw [add_sub_cancel_right]
    exact (pow_dvd_pow 2 (Nat.le_succ_of_le hn)).trans (pow_dvd_pow_of_dvd (by norm_num) _)
  have diff : ∀ n : ℕ, (3 ^ (n + 1) - 3 ^ n : ℤ) = 2 * 3 ^ n := fun n => by ring
  have once : ∀ n : ℕ, Halvings (2 * 3 ^ n) 1 := fun n =>
    ⟨3 ^ n, (by decide : Odd (3 : ℤ)).pow, by rw [pow_one]⟩
  have half : ∀ n : ℕ, d (3 ^ (n + 1)) (3 ^ n) = 1 / 2 := fun n => by
    rw [halving_distance_eq.1 _ _ 1 (diff n ▸ once n), pow_one]
  have unit : ∀ n : ℤ, d (n + 1) n = 1 := fun n => by
    rw [halving_distance_eq.1 _ _ 0 ⟨1, odd_one, by ring⟩]; norm_num
  have no3 : ¬ IsCauchy d fun n => 3 ^ (n + 1) :=
    not_cauchy_of_neighbours one_half_pos fun n => half (n + 1)
  have no1 : ¬ IsCauchy d fun n => (n : ℤ) + 1 :=
    not_cauchy_of_neighbours one_pos fun n => by
      have := unit ((n : ℤ) + 1)
      push_cast
      exact this
  exact ⟨⟨⟨0, fact⟩, fun ⟨_, h⟩ => no3 (cauchy_of_lim halving_distance h), ⟨7, seven⟩,
    fun ⟨_, h⟩ => no1 (cauchy_of_lim halving_distance h)⟩, ⟨fact, seven⟩, ⟨no3, no1⟩,
    fun n => ⟨by ring, ten n⟩, fun n => ⟨diff n, once n, half n⟩, unit, cauchy_iff_neighbours⟩

/-- Drill `dev.ana.near.limits.distances-alone/values-of-sums`. For the halving distance the sums
`3 + 6 + 12 + ⋯`, `4 + 8 + 16 + ⋯` and `7 + 56 + 448 + ⋯` converge to `-3`, `-4`, `-1` and to no other
integer. `1 + 2 + 4 + ⋯` converges to `-1`; multiplying by a fixed integer keeps limits; and
`7 + 7·8 + ⋯ + 7·8^{n-1} = 8^n - 1`, where `8^n → 0`. -/
theorem values_of_sums :
    ((∀ p, Lim d (fun n => ∑ i ∈ Finset.range n, 3 * 2 ^ i) p ↔ p = -3) ∧
      (∀ p, Lim d (fun n => ∑ i ∈ Finset.range n, 4 * 2 ^ i) p ↔ p = -4) ∧
      (∀ p, Lim d (fun n => ∑ i ∈ Finset.range n, 7 * 8 ^ i) p ↔ p = -1)) ∧
    ((3 * 2 ^ 0 = 3 ∧ 3 * 2 ^ 1 = 6 ∧ 3 * 2 ^ 2 = 12 ∧ 3 * 2 ^ 3 = 24) ∧
      (4 * 2 ^ 0 = 4 ∧ 4 * 2 ^ 1 = 8 ∧ 4 * 2 ^ 2 = 16 ∧ 4 * 2 ^ 3 = 32) ∧
      (7 * 8 ^ 0 = 7 ∧ 7 * 8 ^ 1 = 56 ∧ 7 * 8 ^ 2 = 448)) ∧
    Lim d (fun n => ∑ i ∈ Finset.range n, 2 ^ i) (-1) ∧
    (∀ (c : ℤ) (x : ℕ → ℤ) (p : ℤ), Lim d x p → Lim d (fun n => c * x n) (c * p)) ∧
    (∀ n : ℕ, ∑ i ∈ Finset.range n, (7 : ℤ) * 8 ^ i = 8 ^ n - 1) ∧ Lim d (fun n => 8 ^ n) 0 := by
  have only : ∀ {x : ℕ → ℤ} {q : ℤ}, Lim d x q → ∀ p, Lim d x p ↔ p = q := fun hq p =>
    ⟨fun hp => lim_unique halving_distance hp hq, fun e => e ▸ hq⟩
  have two : Lim d (fun n => ∑ i ∈ Finset.range n, 2 ^ i) (-1) := by
    simpa only [Lim, sum_two_dist] using inv_pow_lim (b := 2) (by norm_num)
  have geom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (7 : ℤ) * 8 ^ i = 8 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have eight : Lim d (fun n => 8 ^ n) 0 := by
    refine lim_iff_dvd.2 fun k => ⟨k, fun n hn => ?_⟩
    rw [sub_zero]
    exact (pow_dvd_pow 2 hn).trans (pow_dvd_pow_of_dvd (by norm_num) _)
  refine ⟨⟨only ?_, only ?_, only ?_⟩, by norm_num, two, fun c _ _ h => lim_const_mul c h, geom, eight⟩
  · have := lim_const_mul 3 two
    simp only [Finset.mul_sum] at this
    exact this
  · have := lim_const_mul 4 two
    simp only [Finset.mul_sum] at this
    exact this
  · simp only [geom]
    rw [lim_iff_dvd] at eight ⊢
    simpa using eight

/-! ### Which promise does it keep? -/

section Promises

variable {X Y : Type*}

/-- `f` is continuous at `p`, for the distances `δ` and `δ'`. -/
def ContAt (δ : X → X → ℝ) (δ' : Y → Y → ℝ) (f : X → Y) (p : X) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x, δ x p < r → δ' (f x) (f p) < ε

/-- `f` is continuous: it is so at every point. -/
def Cont (δ : X → X → ℝ) (δ' : Y → Y → ℝ) (f : X → Y) : Prop := ∀ p, ContAt δ δ' f p

/-- `f` is uniformly continuous: one number serves for all pairs of points. -/
def Unif (δ : X → X → ℝ) (δ' : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ x x', δ x x' < r → δ' (f x) (f x') < ε

/-- The Lipschitz inequality. For `L ≥ 0` it says that `f` is a Lipschitz map with the constant `L`. -/
def Lip (δ : X → X → ℝ) (δ' : Y → Y → ℝ) (L : ℝ) (f : X → Y) : Prop :=
  ∀ x x', δ' (f x) (f x') ≤ L * δ x x'

variable {δ : X → X → ℝ} {δ' : Y → Y → ℝ} {f : X → Y}

theorem Unif.cont (h : Unif δ δ' f) : Cont δ δ' f := fun p ε hε =>
  let ⟨r, hr, hf⟩ := h ε hε
  ⟨r, hr, fun x => hf x p⟩

/-- A map with the constant `1` is uniformly continuous, with `ε` itself for all points. -/
theorem Lip.unif (h : Lip δ δ' 1 f) : Unif δ δ' f := fun ε hε =>
  ⟨ε, hε, fun x x' hx => (h x x').trans_lt (by rwa [one_mul])⟩

/-- A continuous map keeps limits. -/
theorem Cont.lim (hδ : IsDistance δ) (hδ' : IsDistance δ') (h : Cont δ δ' f) {x : ℕ → X} {p : X}
    (hx : Lim δ x p) : Lim δ' (fun n => f (x n)) (f p) := by
  refine (lim_iff hδ').2 fun ε hε => ?_
  obtain ⟨r, hr, hf⟩ := h p ε hε
  obtain ⟨N, hN⟩ := (lim_iff hδ).1 hx r hr
  exact ⟨N, fun n hn => hf _ (hN n hn)⟩

end Promises

/-- The usual distance on the real numbers `x ≥ 1`. -/
def fromOne (x y : {x : ℝ // 1 ≤ x}) : ℝ := |(x : ℝ) - y|

/-- Drill `dev.ana.near.limits.distances-alone/away-from-zero`. On the real numbers `x ≥ 1` the map
`1/x` is a Lipschitz map with the constant `1` (option 3). So it is continuous and uniformly continuous,
and the options "not continuous", "continuous, but not uniformly" and "uniformly continuous, but not a
Lipschitz map" are false. The reason: `|1/x - 1/y| = |x - y|/(xy) ≤ |x - y|`, because `xy ≥ 1`. -/
theorem away_from_zero :
    let f : {x : ℝ // 1 ≤ x} → ℝ := fun x => 1 / (x : ℝ)
    (¬ ¬ Cont fromOne line f ∧ ¬ (Cont fromOne line f ∧ ¬ Unif fromOne line f) ∧
      ¬ (Unif fromOne line f ∧ ¬ ∃ L, Lip fromOne line L f) ∧ ∃ L, Lip fromOne line L f) ∧
    Lip fromOne line 1 f ∧
    (∀ x y : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ x * y ∧ |1 / x - 1 / y| = |x - y| / (x * y) ∧
      |x - y| / (x * y) ≤ |x - y|) := by
  intro f
  have calc1 : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ x * y ∧ |1 / x - 1 / y| = |x - y| / (x * y) ∧
      |x - y| / (x * y) ≤ |x - y| := by
    intro x y hx hy
    have hxy : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx hy
    refine ⟨hxy, ?_, div_le_self (abs_nonneg _) hxy⟩
    have e : 1 / x - 1 / y = (y - x) / (x * y) := by
      have : x ≠ 0 := by positivity
      have : y ≠ 0 := by positivity
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < x * y), abs_sub_comm]
  have hL : Lip fromOne line 1 f := by
    intro x y
    obtain ⟨_, h1, h2⟩ := calc1 x y x.2 y.2
    rw [one_mul]
    exact h1.trans_le h2
  exact ⟨⟨not_not.2 hL.unif.cont, fun h => h.2 hL.unif, fun h => h.2 ⟨1, hL⟩, 1, hL⟩, hL, calc1⟩

/-- The circle of the positions of an hour hand has the positive length `12`. -/
local instance : Fact ((0 : ℝ) < 12) := ⟨by norm_num⟩

/-- The number `t` with `0 ≤ t < 12` that is read off from a position of the hour hand. -/
noncomputable def number (p : AddCircle (12 : ℝ)) : ℝ := AddCircle.equivIco 12 0 p

/-- The way back: the position for a number `t` with `0 ≤ t < 12`. -/
noncomputable def position (t : Set.Ico (0 : ℝ) 12) : AddCircle (12 : ℝ) :=
  ((t : ℝ) : AddCircle (12 : ℝ))

/-- The distance on the circle is the shorter way round. -/
theorem clock_dist {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 12) (ht : t ∈ Set.Ico (0 : ℝ) 12) :
    dist (s : AddCircle (12 : ℝ)) t = min |s - t| (12 - |s - t|) := by
  have small : ∀ x : ℝ, |x| ≤ 6 → ‖(x : AddCircle (12 : ℝ))‖ = |x| := fun x hx =>
    (AddCircle.norm_coe_eq_abs_iff 12 (by norm_num)).2 (by norm_num; linarith)
  have big : ∀ x : ℝ, 6 < x → x < 12 → ‖(x : AddCircle (12 : ℝ))‖ = 12 - x := by
    intro x h1 h2
    have e : ((x - 12 : ℝ) : AddCircle (12 : ℝ)) = x := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← e, small _ (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_neg (by linarith)]
    ring
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  rcases le_or_gt |s - t| 6 with h | h
  · rw [small _ h, min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]
    rcases abs_cases (s - t) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at h ⊢
      exact big _ h (by linarith [hs.2, ht.1])
    · rw [e] at h ⊢
      rw [← norm_neg, ← AddCircle.coe_neg]
      exact big _ h (by linarith [ht.2, hs.1])

theorem number_coe {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 12) : number t = t :=
  AddCircle.equivIco_coe_of_mem (p := 12) (a := 0) (by simpa using ht)

/-- Drill `dev.ana.near.limits.distances-alone/clock-number`. Positions of the hour hand are the points
of a circle of length `12`, and their distance is the shorter way round. The map from a position to its
number `t` with `0 ≤ t < 12` is not continuous: it is not continuous at the top, and it is continuous at
every other position. One minute before twelve the number is `12 - 1/60`, at twelve it is `0`, and the
distance of the two positions is `1/60` of an hour. The way back, from the number to the position, is a
Lipschitz map with the constant `1`, so it is continuous. -/
theorem clock_number :
    ¬ Cont dist line number ∧
    (∀ s ∈ Set.Ico (0 : ℝ) 12, ∀ t ∈ Set.Ico (0 : ℝ) 12,
      dist (s : AddCircle (12 : ℝ)) t = min |s - t| (12 - |s - t|)) ∧
    ((∀ t ∈ Set.Ico (0 : ℝ) 12, number t = t) ∧
      ∀ p, number p ∈ Set.Ico (0 : ℝ) 12 ∧ (number p : AddCircle (12 : ℝ)) = p) ∧
    (¬ ContAt dist line number 0 ∧ ∀ p ≠ 0, ContAt dist line number p) ∧
    (number ((12 - 1 / 60 : ℝ) : AddCircle (12 : ℝ)) = 12 - 1 / 60 ∧ number 0 = 0 ∧
      dist ((12 - 1 / 60 : ℝ) : AddCircle (12 : ℝ)) 0 = 1 / 60) ∧
    ((∀ t, position t = ((t : ℝ) : AddCircle (12 : ℝ))) ∧
      Lip (fun s t : Set.Ico (0 : ℝ) 12 => |(s : ℝ) - t|) dist 1 position ∧
      Cont (fun s t : Set.Ico (0 : ℝ) 12 => |(s : ℝ) - t|) dist position) := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 12 := by norm_num
  have zero : number 0 = 0 := by
    have := number_coe h0
    rwa [AddCircle.coe_zero] at this
  have near : ∀ r : ℝ, 0 < r → r ≤ 1 → 12 - r ∈ Set.Ico (0 : ℝ) 12 ∧
      dist ((12 - r : ℝ) : AddCircle (12 : ℝ)) 0 = r := by
    intro r hr hr1
    have hm : 12 - r ∈ Set.Ico (0 : ℝ) 12 := ⟨by linarith, by linarith⟩
    refine ⟨hm, ?_⟩
    have := clock_dist hm h0
    rw [AddCircle.coe_zero, sub_zero, abs_of_nonneg hm.1, min_eq_right (by linarith)] at this
    rw [this]; ring
  have top : ¬ ContAt dist line number 0 := by
    intro h
    obtain ⟨r, hr, hf⟩ := h 1 one_pos
    have hpos : 0 < min (r / 2) 1 := lt_min (by linarith) one_pos
    obtain ⟨hm, hd⟩ := near _ hpos (min_le_right _ _)
    have := hf _ (hd.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    rw [number_coe hm, zero, line, sub_zero, abs_of_nonneg hm.1] at this
    linarith [min_le_right (r / 2) (1 : ℝ)]
  have back : Lip (fun s t : Set.Ico (0 : ℝ) 12 => |(s : ℝ) - t|) dist 1 position := by
    intro s t
    rw [one_mul, position, position, clock_dist s.2 t.2]
    exact min_le_left _ _
  obtain ⟨hm, hd⟩ := near (1 / 60) (by norm_num) (by norm_num)
  refine ⟨fun h => top (h 0), fun s hs t ht => clock_dist hs ht, ⟨fun t => number_coe, fun p => ?_⟩,
    ⟨top, fun p hp => ?_⟩, ⟨number_coe hm, zero, hd⟩, fun _ => rfl, back, back.unif.cont⟩
  · have := (AddCircle.equivIco (12 : ℝ) 0 p).2
    exact ⟨⟨this.1, this.2.trans_eq (zero_add _)⟩, AddCircle.coe_equivIco⟩
  · have hc : ContinuousAt number p :=
      continuous_subtypeVal.continuousAt.comp
        (AddCircle.continuousAt_equivIco 12 0 (by rwa [AddCircle.coe_zero]))
    intro ε hε
    obtain ⟨r, hr, hf⟩ := Metric.continuousAt_iff.1 hc ε hε
    exact ⟨r, hr, fun x hx => hf hx⟩

/-- Drill `dev.ana.near.limits.distances-alone/seen-through-halvings`. From the integers with the halving
distance to the real numbers with the usual one, "`1` if `n` is odd, else `0`" and the remainder on
division by `4` are continuous, and "`1` if `n ≥ 0`, else `0`" and `|n|` are not. Integers closer than `1`
are both even or both odd; integers closer than `½` have the same remainder. So for the first and the
third the one `δ = ½` serves for all points and every `ε`. `1, 3, 7, 15, …` converges to `-1`, these
numbers are positive and `-1` is not; `2, 4, 8, …` converges to `0`, and the values `|n|` do not. -/
theorem seen_through_halvings :
    let odd : ℤ → ℝ := fun n => if Odd n then 1 else 0
    let sign : ℤ → ℝ := fun n => if 0 ≤ n then 1 else 0
    let rem : ℤ → ℝ := fun n => ((n % 4 : ℤ) : ℝ)
    let size : ℤ → ℝ := fun n => |(n : ℝ)|
    (Cont d line odd ∧ ¬ Cont d line sign ∧ Cont d line rem ∧ ¬ Cont d line size) ∧
    ((∀ m n, d m n < 1 → (Odd m ↔ Odd n)) ∧ (∀ m n, d m n < 1 / 2 → 4 ∣ m - n ∧ m % 4 = n % 4)) ∧
    (∀ ε > 0, ∀ m n, d m n < 1 / 2 → line (odd m) (odd n) < ε ∧ line (rem m) (rem n) < ε) ∧
    (Lim d (fun n => 2 ^ (n + 1) - 1) (-1) ∧ (∀ n : ℕ, (0 : ℤ) < 2 ^ (n + 1) - 1) ∧
      ¬ Lim line (fun n => sign (2 ^ (n + 1) - 1)) (sign (-1))) ∧
    (Lim d (fun n => 2 ^ (n + 1)) 0 ∧ ¬ Lim line (fun n => size (2 ^ (n + 1))) (size 0)) := by
  intro odd sign rem size
  have parity : ∀ m n, d m n < 1 → (Odd m ↔ Odd n) := by
    intro m n h
    have := (d_lt_iff m n 0).1 (by simpa using h)
    rw [zero_add, pow_one] at this
    rw [Int.odd_iff, Int.odd_iff]
    omega
  have four : ∀ m n, d m n < 1 / 2 → 4 ∣ m - n ∧ m % 4 = n % 4 := by
    intro m n h
    have := (d_lt_iff m n 1).1 (by simpa using h)
    norm_num at this
    exact ⟨this, by omega⟩
  have same : ∀ ε > 0, ∀ m n, d m n < 1 / 2 →
      line (odd m) (odd n) < ε ∧ line (rem m) (rem n) < ε := by
    intro ε hε m n h
    have e1 : odd m = odd n := by simp only [odd, parity m n (h.trans one_half_lt_one)]
    have e2 : rem m = rem n := by simp only [rem, (four m n h).2]
    rw [e1, e2, (line_distance.zero_iff _ _).2 rfl, (line_distance.zero_iff _ _).2 rfl]
    exact ⟨hε, hε⟩
  have pow : Lim d (fun n => 2 ^ (n + 1)) 0 := by
    refine lim_iff_dvd.2 fun k => ⟨k, fun n hn => ?_⟩
    rw [sub_zero]
    exact pow_dvd_pow 2 (Nat.le_succ_of_le hn)
  have minus : Lim d (fun n => 2 ^ (n + 1) - 1) (-1) := by
    rw [lim_iff_dvd] at pow ⊢
    simpa using pow
  have pos : ∀ n : ℕ, (0 : ℤ) < 2 ^ (n + 1) - 1 := by
    intro n
    have : (1 : ℤ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    omega
  have far : ∀ {x : ℕ → ℝ} {p : ℝ}, (∀ n, 1 ≤ line (x n) p) → ¬ Lim line x p := by
    intro x p h hl
    have := ge_of_tendsto' hl h
    linarith
  have no1 : ¬ Lim line (fun n => sign (2 ^ (n + 1) - 1)) (sign (-1)) := by
    refine far fun n => ?_
    simp only [sign, (pos n).le, ite_true]
    norm_num [line]
  have no3 : ¬ Lim line (fun n => size (2 ^ (n + 1))) (size 0) := by
    refine far fun n => ?_
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    simpa [line, size] using this
  refine ⟨⟨fun p ε hε => ⟨1 / 2, one_half_pos, fun x hx => (same ε hε x p hx).1⟩, fun h => ?_,
    fun p ε hε => ⟨1 / 2, one_half_pos, fun x hx => (same ε hε x p hx).2⟩, fun h => ?_⟩,
    ⟨parity, four⟩, same, ⟨minus, pos, no1⟩, pow, no3⟩
  · exact no1 (h.lim halving_distance line_distance minus)
  · exact no3 (h.lim halving_distance line_distance pow)

/-! ### Witnesses -/

/-- The pair of sequences `x`, `y` shows that `f` is not uniformly continuous: the distances of the
points tend to `0`, those of their images do not. -/
def Shows (f : ℝ → ℝ) (x y : ℕ → ℝ) : Prop :=
  Tendsto (fun n => |y n - x n|) atTop (𝓝 0) ∧ ¬ Tendsto (fun n => |f (y n) - f (x n)|) atTop (𝓝 0)

/-- Such a pair does show it. -/
theorem Shows.not_unif {f : ℝ → ℝ} {x y : ℕ → ℝ} (h : Shows f x y) : ¬ Unif line line f := by
  intro hf
  refine h.2 (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨r, hr, hd⟩ := hf ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.1.eventually_lt_const hr)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_abs]
  exact hd _ _ (hN n hn)

/-- Drill `dev.ana.near.limits.distances-alone/which-pair`. Of the four pairs only `n` and `n + 1/n`
(option 1) passes the test `Shows`: the distances of its points tend to 0 and those of the images do not. For
`n` and `n + 1` the points do not come close to each other; for `0` and `1/n`, and for `n` and `n + 1/n²`, the points do, and so do the images. The distances
of the images are `2 + 1/n² > 2` for option 1 and `2/n + 1/n⁴` for option 3. -/
theorem which_pair :
    let f : ℝ → ℝ := fun x => x ^ 2
    let N : ℕ → ℝ := fun n => (n : ℝ) + 1
    (¬ Shows f N (fun n => N n + 1) ∧ Shows f N (fun n => N n + 1 / N n) ∧
      ¬ Shows f (fun _ => 0) (fun n => 1 / N n) ∧ ¬ Shows f N (fun n => N n + 1 / N n ^ 2)) ∧
    ¬ Unif line line f ∧
    (∀ g : ℝ → ℝ, ∀ x y : ℕ → ℝ, Shows g x y → ¬ Unif line line g) ∧
    (¬ Tendsto (fun n => |N n + 1 - N n|) atTop (𝓝 0) ∧
      Tendsto (fun n => |f (1 / N n) - f 0|) atTop (𝓝 0) ∧
      Tendsto (fun n => |f (N n + 1 / N n ^ 2) - f (N n)|) atTop (𝓝 0)) ∧
    (∀ x : ℝ, 0 < x → (x + 1 / x) ^ 2 - x ^ 2 = 2 + 1 / x ^ 2 ∧ 2 < 2 + 1 / x ^ 2 ∧
      (x + 1 / x ^ 2) ^ 2 - x ^ 2 = 2 / x + 1 / x ^ 4) := by
  intro f N
  have pos : ∀ n, 0 < N n := fun n => by positivity
  have inv : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have id2 : ∀ x : ℝ, 0 < x → (x + 1 / x) ^ 2 - x ^ 2 = 2 + 1 / x ^ 2 ∧ 2 < 2 + 1 / x ^ 2 ∧
      (x + 1 / x ^ 2) ^ 2 - x ^ 2 = 2 / x + 1 / x ^ 4 := by
    intro x hx
    refine ⟨?_, lt_add_of_pos_right _ (by positivity), ?_⟩ <;> field_simp <;> ring
  have a : ¬ Tendsto (fun n => |N n + 1 - N n|) atTop (𝓝 0) := by
    simp only [add_sub_cancel_left, abs_one]
    intro h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  have b : Shows f N (fun n => N n + 1 / N n) := by
    constructor
    · simpa only [add_sub_cancel_left, abs_zero] using inv.abs
    · intro h
      have : (2 : ℝ) ≤ 0 := ge_of_tendsto' h fun n => by
        obtain ⟨h1, h2, _⟩ := id2 (N n) (pos n)
        simp only [f, h1]
        exact h2.le.trans (le_abs_self _)
      norm_num at this
  have c : Tendsto (fun n => |f (1 / N n) - f 0|) atTop (𝓝 0) := by
    have := (inv.pow 2).abs
    simpa [f] using this
  have e : Tendsto (fun n => |f (N n + 1 / N n ^ 2) - f (N n)|) atTop (𝓝 0) := by
    have h : Tendsto (fun n => |2 * (1 / N n) + (1 / N n) ^ 4|) atTop (𝓝 0) := by
      simpa using ((inv.const_mul 2).add (inv.pow 4)).abs
    refine h.congr fun n => ?_
    simp only [f, (id2 (N n) (pos n)).2.2]
    congr 1
    rw [mul_one_div, one_div_pow]
  exact ⟨⟨fun h => a h.1, b, fun h => h.2 c, fun h => h.2 e⟩, b.not_unif,
    fun _ _ _ h => h.not_unif, ⟨a, c, e⟩, id2⟩

/-- Drill `dev.ana.near.limits.distances-alone/squares-by-halvings`. With the halving distance on both
sides `n ↦ n²` is a Lipschitz map with the constant `1` (option 3), so it is uniformly continuous and
continuous, and the other three options are false. The reason: `m² - n² = (m - n)(m + n)` can be halved at
least as often as `m - n`. On the real line the same formula gives no uniformly continuous map. -/
theorem squares_by_halvings :
    let f : ℤ → ℤ := fun n => n ^ 2
    (¬ ¬ Cont d d f ∧ ¬ (Cont d d f ∧ ¬ Unif d d f) ∧ ¬ (Unif d d f ∧ ¬ ∃ L, Lip d d L f) ∧
      Lip d d 1 f) ∧
    (∀ m n : ℤ, m ^ 2 - n ^ 2 = (m - n) * (m + n)) ∧
    (∀ (m n : ℤ) (k : ℕ), 2 ^ k ∣ m - n → 2 ^ k ∣ m ^ 2 - n ^ 2) ∧
    ¬ Unif line line fun x => x ^ 2 := by
  intro f
  have prod : ∀ m n : ℤ, m ^ 2 - n ^ 2 = (m - n) * (m + n) := fun m n => by ring
  have dvd : ∀ (m n : ℤ) (k : ℕ), 2 ^ k ∣ m - n → 2 ^ k ∣ m ^ 2 - n ^ 2 := fun m n k h => by
    rw [prod]; exact h.mul_right _
  have hL : Lip d d 1 f := by
    intro m n
    rw [one_mul]
    by_cases h : m - n = 0
    · rw [sub_eq_zero.1 h, halving_distance_eq.2.1, halving_distance_eq.2.1]
    · rw [d, d, size_of_ne h, size_le_iff]
      exact dvd _ _ _ ((dvd_iff_le h _).2 le_rfl)
  exact ⟨⟨not_not.2 hL.unif.cont, fun h => h.2 hL.unif, fun h => h.2 ⟨1, hL⟩, hL⟩, prod, dvd,
    which_pair.2.1⟩

/-- Drill `dev.ana.near.limits.distances-alone/moving-points`. The claim is false. Line 1 (counted from
`0`) does not follow: a continuous map between metric spaces need not have, for `ε > 0`, one `δ` that
serves for all pairs of points. Lines 2 and 3 do follow from what stands before them, in all metric
spaces. What continuity gives is a `δ` for each point `p`. For `1/x` on the numbers with `0 < x ≤ 1` and
`ε = 1` no `δ` serves: `1/n` and `1/(n+1)` come as close as you like, and their images differ by `1`. -/
theorem moving_points :
    -- the claim
    (¬ ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y), Continuous f →
      ∀ x : ℕ → X, CauchySeq x → CauchySeq fun n => f (x n)) ∧
    -- line 1
    (¬ ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y), Continuous f →
      ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → dist (f x) (f y) < ε) ∧
    -- line 2
    (∀ (X : Type*) [MetricSpace X] (x : ℕ → X), CauchySeq x →
      ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (x m) (x n) < δ) ∧
    -- line 3
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (f : X → Y) (x : ℕ → X) (ε δ : ℝ) (N : ℕ),
      (∀ a b, dist a b < δ → dist (f a) (f b) < ε) →
      (∀ m ≥ N, ∀ n ≥ N, dist (x m) (x n) < δ) →
      ∀ m ≥ N, ∀ n ≥ N, dist (f (x m)) (f (x n)) < ε) ∧
    -- what continuity gives
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (f : X → Y), Continuous f ↔
      ∀ p, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x p < δ → dist (f x) (f p) < ε) ∧
    -- the example
    (Continuous recip ∧ (∀ x, recip x = 1 / (x : ℝ)) ∧
      (∀ n, (unitFrac n : ℝ) = 1 / (n + 1)) ∧
      (∀ n, dist (recip (unitFrac n)) (recip (unitFrac (n + 1))) = 1) ∧
      (∀ δ > 0, ∃ n, dist (unitFrac n) (unitFrac (n + 1)) < δ) ∧
      ¬ ∃ δ > 0, ∀ x y : HalfOpen, dist x y < δ → dist (recip x) (recip y) < 1) := by
  have apart : ∀ n, dist (recip (unitFrac n)) (recip (unitFrac (n + 1))) = 1 := by
    intro n
    rw [recip_unitFrac, recip_unitFrac, Real.dist_eq]
    norm_num
  have close : ∀ δ > 0, ∃ n, dist (unitFrac n) (unitFrac (n + 1)) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 cauchy_not_kept.1.2.1 δ hδ
    exact ⟨N, hN N le_rfl (N + 1) (Nat.le_succ N)⟩
  have none : ¬ ∃ δ > 0, ∀ x y : HalfOpen, dist x y < δ → dist (recip x) (recip y) < 1 := by
    rintro ⟨δ, hδ, h⟩
    obtain ⟨n, hn⟩ := close δ hδ
    exact (h _ _ hn).ne (apart n)
  exact ⟨cauchy_not_kept.2.2.2.1, fun h => none (h HalfOpen ℝ recip recip_continuous 1 one_pos),
    fun X _ x hx => Metric.cauchySeq_iff.1 hx,
    fun X Y _ _ f x ε δ N hf hN m hm n hn => hf _ _ (hN m hm n hn),
    fun X Y _ _ f => Metric.continuous_iff,
    recip_continuous, fun _ => rfl, fun _ => rfl, apart, close, none⟩

/-! ### The same limits? -/

/-- If a ball around `p` contains `p` alone, only the sequences that stand still at `p` from some place on
converge to `p`. -/
theorem lim_iff_const {X : Type*} {δ : X → X → ℝ} (h : IsDistance δ) {p : X} {r : ℝ} (hr : 0 < r)
    (hp : ∀ y, y ≠ p → r ≤ δ y p) (x : ℕ → X) : Lim δ x p ↔ ∃ N, ∀ n ≥ N, x n = p := by
  rw [lim_iff h]
  constructor
  · intro hx
    obtain ⟨N, hN⟩ := hx r hr
    refine ⟨N, fun n hn => ?_⟩
    by_contra hne
    exact absurd (hN n hn) (not_lt.2 (hp _ hne))
  · rintro ⟨N, hN⟩ s hs
    refine ⟨N, fun n hn => ?_⟩
    change δ (x n) p < s
    rwa [hN n hn, (h.zero_iff p p).2 rfl]

/-- The usual distance on the integers. -/
def usual (m n : ℤ) : ℝ := |(m : ℝ) - n|

/-- The distance `|m³ - n³|` on the integers. -/
def cubes (m n : ℤ) : ℝ := |(m : ℝ) ^ 3 - (n : ℝ) ^ 3|

/-- The distance `√|m - n|` on the integers. -/
noncomputable def root (m n : ℤ) : ℝ := √|(m : ℝ) - n|

/-- The distance by zeros at the end: `1/10^v` if `10^v` is the largest power of ten that divides
`m - n ≠ 0`, that is if `m - n` ends in exactly `v` zeros, and `0` if `m = n`. -/
noncomputable abbrev zeros : ℤ → ℤ → ℝ := Arche.Developments.DistancesAlone.Claim12.D

/-- `zeros` is the distance that the drill describes. -/
theorem zeros_eq :
    (∀ (m n : ℤ) (v : ℕ), (10 : ℤ) ^ v ∣ m - n → ¬ (10 : ℤ) ^ (v + 1) ∣ m - n →
      zeros m n = 1 / 10 ^ v) ∧ (∀ n, zeros n n = 0) ∧
    ∀ m n : ℤ, m ≠ n → ∃! v : ℕ, (10 : ℤ) ^ v ∣ m - n ∧ ¬ (10 : ℤ) ^ (v + 1) ∣ m - n := by
  refine ⟨Developments.DistancesAlone.Claim12.certificate.1.1,
    Developments.DistancesAlone.Claim12.certificate.1.2.1, fun m n h => ?_⟩
  have key := Developments.DistancesAlone.Claim12.dvd_iff_le10 (sub_ne_zero.2 h)
  simp only [key]
  exact ⟨multiplicity (10 : ℤ) (m - n), ⟨le_rfl, by omega⟩, fun v hv => by omega⟩

/-- Drill `dev.ana.near.limits.distances-alone/same-limits-integers`. All four, and the usual distance,
are distances on the integers. The smaller of `|m - n|` and `1`, `|m³ - n³|` and `√|m - n|` have the same
convergent sequences with the same limits as `|m - n|`; the distance by zeros at the end has not. For the
usual distance and for those three, different integers have at least the distance `1`, and a sequence
converges to `p` exactly when it is `p` from some place on. For the distance by zeros at the end
`10, 100, 1000, …` converges to `0`, and for the usual one it converges to nothing. -/
theorem same_limits_integers :
    (AgreeOnLimits usual (cut usual) ∧ ¬ AgreeOnLimits usual zeros ∧ AgreeOnLimits usual cubes ∧
      AgreeOnLimits usual root) ∧
    (IsDistance usual ∧ IsDistance (cut usual) ∧ IsDistance zeros ∧ IsDistance cubes ∧
      IsDistance root) ∧
    (∀ m n, cut usual m n = min |(m : ℝ) - n| 1) ∧
    ((∀ (m n : ℤ) (v : ℕ), (10 : ℤ) ^ v ∣ m - n → ¬ (10 : ℤ) ^ (v + 1) ∣ m - n →
        zeros m n = 1 / 10 ^ v) ∧ (∀ n, zeros n n = 0) ∧
      ∀ m n : ℤ, m ≠ n → ∃! v : ℕ, (10 : ℤ) ^ v ∣ m - n ∧ ¬ (10 : ℤ) ^ (v + 1) ∣ m - n) ∧
    (∀ m n, m ≠ n → 1 ≤ usual m n ∧ 1 ≤ cut usual m n ∧ 1 ≤ cubes m n ∧ 1 ≤ root m n) ∧
    (∀ (x : ℕ → ℤ) (p : ℤ), (Lim usual x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧
      (Lim (cut usual) x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧ (Lim cubes x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧
      (Lim root x p ↔ ∃ N, ∀ n ≥ N, x n = p)) ∧
    (Lim zeros (fun n => 10 ^ (n + 1)) 0 ∧ ∀ p, ¬ Lim usual (fun n => 10 ^ (n + 1)) p) := by
  have hu : IsDistance usual := distance_of_injective Int.cast_injective
  have hc : IsDistance cubes :=
    distance_of_injective (cube_injective.comp (Int.cast_injective (α := ℝ)))
  have hr : IsDistance root := by
    have h := which_are_distances.1.1
    exact ⟨fun m n => h.nonneg m n, fun m n => (h.zero_iff m n).trans Int.cast_inj,
      fun m n => h.symm m n, fun m k n => h.triangle m k n⟩
  have one : ∀ m n : ℤ, m ≠ n → 1 ≤ |(m : ℝ) - n| := fun m n h => by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  have away : ∀ m n, m ≠ n →
      1 ≤ usual m n ∧ 1 ≤ cut usual m n ∧ 1 ≤ cubes m n ∧ 1 ≤ root m n := by
    intro m n h
    refine ⟨one m n h, le_min (one m n h) le_rfl, ?_, Real.one_le_sqrt.2 (one m n h)⟩
    have : m ^ 3 ≠ n ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).injective.ne h
    have := one _ _ this
    push_cast at this
    exact this
  have lims : ∀ (x : ℕ → ℤ) (p : ℤ), (Lim usual x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧
      (Lim (cut usual) x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧ (Lim cubes x p ↔ ∃ N, ∀ n ≥ N, x n = p) ∧
      (Lim root x p ↔ ∃ N, ∀ n ≥ N, x n = p) := fun x p =>
    ⟨lim_iff_const hu one_pos (fun y h => (away y p h).1) x,
      lim_iff_const (cut_distance hu) one_pos (fun y h => (away y p h).2.1) x,
      lim_iff_const hc one_pos (fun y h => (away y p h).2.2.1) x,
      lim_iff_const hr one_pos (fun y h => (away y p h).2.2.2) x⟩
  have pow : Lim zeros (fun n => 10 ^ (n + 1)) 0 := by
    refine Developments.DistancesAlone.Claim12.lim_D_iff.2 fun k => ⟨k, fun n hn => ?_⟩
    rw [sub_zero]
    exact pow_dvd_pow 10 (Nat.le_succ_of_le hn)
  have no : ∀ p, ¬ Lim usual (fun n => 10 ^ (n + 1)) p := by
    intro p h
    obtain ⟨N, hN⟩ := (lims _ p).1.1 h
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    have : (0 : ℤ) < 10 ^ (N + 1) := by positivity
    rw [pow_succ] at h2
    omega
  exact ⟨⟨fun x p => (lims x p).1.trans (lims x p).2.1.symm, fun h => no 0 ((h _ 0).2 pow),
    fun x p => (lims x p).1.trans (lims x p).2.2.1.symm,
    fun x p => (lims x p).1.trans (lims x p).2.2.2.symm⟩,
    ⟨hu, cut_distance hu, Developments.DistancesAlone.Claim12.isDistance_D, hc, hr⟩,
    fun _ _ => rfl, zeros_eq, away, lims, pow, no⟩

/-- The distance `|m - n|` on the positive integers. -/
def plain (m n : ℕ+) : ℝ := |(m : ℝ) - n|

/-- The distance `|1/m - 1/n|` on the positive integers. -/
noncomputable def reciprocal (m n : ℕ+) : ℝ := |1 / (m : ℝ) - 1 / n|

/-- The sequence `1, 2, 3, …`. -/
def count (n : ℕ) : ℕ+ := n.succPNat

/-- `|1/m - 1/n| ≥ 1/(n(n+1))` for `m ≠ n`. -/
theorem reciprocal_gap {m n : ℕ+} (h : m ≠ n) : 1 / ((n : ℝ) * (n + 1)) ≤ reciprocal m n := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast m.pos
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have key : (m : ℝ) ≤ |(n : ℝ) - m| * (n + 1) := by
    rcases lt_or_gt_of_ne h with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      nlinarith
  have e : 1 / (m : ℝ) - 1 / n = (n - m) / (m * n) := by field_simp
  rw [reciprocal, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m * n),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Drill `dev.ana.near.limits.distances-alone/same-cauchy`. Two distances on a set with the same
convergent sequences and the same limits need not have the same Cauchy sequences. On the positive
integers `|m - n|` and `|1/m - 1/n|` have the same limits: for both a small ball around `n` contains `n`
alone. But `1, 2, 3, …` is a Cauchy sequence for the second and not for the first, and for the second it
converges to none of these numbers. -/
theorem same_cauchy :
    (¬ ∀ (X : Type) (δ δ' : X → X → ℝ), IsDistance δ → IsDistance δ' → AgreeOnLimits δ δ' →
      ∀ x : ℕ → X, IsCauchy δ x ↔ IsCauchy δ' x) ∧
    (IsDistance plain ∧ IsDistance reciprocal ∧ AgreeOnLimits plain reciprocal) ∧
    (∀ n, ∃ r > 0, ball plain n r = {n} ∧ ball reciprocal n r = {n}) ∧
    ((∀ n, (count n : ℕ) = n + 1) ∧ IsCauchy reciprocal count ∧ ¬ IsCauchy plain count ∧
      ∀ p, ¬ Lim reciprocal count p) := by
  have inj : Function.Injective fun m : ℕ+ => (m : ℝ) :=
    fun a b h => PNat.coe_injective (Nat.cast_injective h)
  have hp : IsDistance plain := distance_of_injective inj
  have hr : IsDistance reciprocal := distance_of_injective (g := fun m : ℕ+ => 1 / (m : ℝ))
    fun a b h => inj (by simpa using h)
  have gap : ∀ {m n : ℕ+}, m ≠ n → 1 ≤ plain m n := fun {m n} h => by
    have : ((m : ℕ) : ℤ) ≠ (n : ℕ) := fun e => h (PNat.coe_injective (Nat.cast_injective e))
    have := Int.one_le_abs (sub_ne_zero.2 this)
    unfold plain
    exact_mod_cast this
  have rpos : ∀ n : ℕ+, (0 : ℝ) < 1 / ((n : ℝ) * (n + 1)) := fun n => by
    have : (0 : ℝ) < n := by exact_mod_cast n.pos
    positivity
  have agree : AgreeOnLimits plain reciprocal := fun x p =>
    (lim_iff_const hp one_pos (fun _ => gap) x).trans
      (lim_iff_const hr (rpos p) (fun _ => reciprocal_gap) x).symm
  have alone : ∀ {δ : ℕ+ → ℕ+ → ℝ}, IsDistance δ → ∀ {n : ℕ+} {r : ℝ}, 0 < r →
      (∀ m, m ≠ n → r ≤ δ m n) → ball δ n r = {n} := by
    intro δ hδ n r hr0 h
    ext m
    constructor
    · intro hm
      by_contra hne
      exact absurd hm (not_lt.2 (h m hne))
    · rintro rfl
      change δ m m < r
      rwa [(hδ.zero_iff m m).2 rfl]
  have cau : IsCauchy reciprocal count := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cauchySeq
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [Real.dist_eq] at this
    simpa [reciprocal, count] using this
  have next : ∀ n, count (n + 1) ≠ count n := fun n h => by
    have := congrArg PNat.val h
    simp [count] at this
  have nocau : ¬ IsCauchy plain count := by
    intro h
    obtain ⟨N, hN⟩ := h 1 one_pos
    exact absurd (hN (N + 1) (Nat.le_succ N) N le_rfl) (not_lt.2 (gap (next N)))
  refine ⟨fun h => nocau ((h _ _ _ hp hr agree _).2 cau), ⟨hp, hr, agree⟩, fun n => ?_,
    fun n => rfl, cau, nocau, fun p h => ?_⟩
  · refine ⟨min 1 (1 / ((n : ℝ) * (n + 1))), lt_min one_pos (rpos n),
      alone hp (lt_min one_pos (rpos n)) fun m h => (min_le_left _ _).trans (gap h),
      alone hr (lt_min one_pos (rpos n)) fun m h => (min_le_right _ _).trans (reciprocal_gap h)⟩
  · exact nocau (cauchy_of_lim hp ((agree _ p).2 h))

end Arche.Drills.Items.DistancesAlone
