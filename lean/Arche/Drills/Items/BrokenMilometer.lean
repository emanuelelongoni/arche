import Arche.Lessons.RiemannIntegral.Fundamental

set_option autoImplicit false

namespace Arche.Drills.Items.BrokenMilometer

/-!
Certificates for the drills of
`library/drills/dev.ana.integral.fundamental-one.broken-milometer.yaml`.

Cuttings, lower and upper sums and the integral are those of the certificates of the atoms, in
`Arche.Lessons.RiemannIntegral.Defs`. A `Partition a b` cuts the numbers from `a` to `b` into finitely
many pieces, `lo f x y` and `hi f x y` are the greatest lower and the least upper bound of `f` from `x`
to `y`, `lower f p` and `upper f p` are the two sums, and `Integrable f a b` says that `f` is bounded
and that for every `ε > 0` some cutting has sums that differ by less than `ε`. `integral f a b` is the
number between all these sums, with the sign turned if `b < a`. `integral_eq` shows that it is
Mathlib's integral wherever both exist.
-/

open Set Filter Topology
open Arche.Lessons.RiemannIntegral
open Arche.Lessons.RiemannIntegral.Defs

/-! ### Tools -/

/-- A lowest value is the greatest lower bound. -/
theorem lo_eq {f : ℝ → ℝ} {x y m : ℝ} (h : IsLeast (f '' Icc x y) m) : lo f x y = m := h.csInf_eq

/-- A highest value is the least upper bound. -/
theorem hi_eq {f : ℝ → ℝ} {x y m : ℝ} (h : IsGreatest (f '' Icc x y) m) : hi f x y = m := h.csSup_eq

/-- On a piece the lowest value of a function that never falls is at the left end. -/
theorem least_of_mono {f : ℝ → ℝ} {x y : ℝ} (e : x ≤ y) (h : MonotoneOn f (Icc x y)) :
    IsLeast (f '' Icc x y) (f x) :=
  ⟨mem_image_of_mem f (left_mem_Icc.2 e), by
    rintro _ ⟨t, ht, rfl⟩; exact h (left_mem_Icc.2 e) ht ht.1⟩

/-- On a piece the highest value of a function that never falls is at the right end. -/
theorem greatest_of_mono {f : ℝ → ℝ} {x y : ℝ} (e : x ≤ y) (h : MonotoneOn f (Icc x y)) :
    IsGreatest (f '' Icc x y) (f y) :=
  ⟨mem_image_of_mem f (right_mem_Icc.2 e), by
    rintro _ ⟨t, ht, rfl⟩; exact h ht (right_mem_Icc.2 e) ht.2⟩

/-- The integral by cuttings is Mathlib's integral, for every function that has both. -/
theorem integral_eq {f : ℝ → ℝ} {a b : ℝ} (h : Integrable f a b)
    (i : IntervalIntegrable f MeasureTheory.volume a b) : integral f a b = ∫ t in a..b, f t := by
  apply h.unique
  intro p
  have B := h.1
  clear h
  induction p with
  | @one x y e =>
    have L := intervalIntegral.integral_mono_on e.le
      (intervalIntegrable_const (c := lo f x y)) i (fun _ ht => (B.bounds ht).1)
    have U := intervalIntegral.integral_mono_on e.le i
      (intervalIntegrable_const (c := hi f x y)) (fun _ ht => (B.bounds ht).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at L U
    exact ⟨L, U⟩
  | @join x d y p q l r =>
    have i₁ : IntervalIntegrable f MeasureTheory.volume x d := i.mono_set (by
      rw [uIcc_of_le p.lt.le, uIcc_of_le (p.lt.trans q.lt).le]
      exact Icc_subset_Icc le_rfl q.lt.le)
    have i₂ : IntervalIntegrable f MeasureTheory.volume d y := i.mono_set (by
      rw [uIcc_of_le q.lt.le, uIcc_of_le (p.lt.trans q.lt).le]
      exact Icc_subset_Icc p.lt.le le_rfl)
    have A := l i₁ (B.sub le_rfl q.lt.le)
    have C := r i₂ (B.sub p.lt.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
    exact ⟨add_le_add A.1 C.1, add_le_add A.2 C.2⟩

/-- For a continuous function the integral by cuttings is Mathlib's integral, for ends in any order. -/
theorem integral_eq_of_continuous {f : ℝ → ℝ} (h : Continuous f) (a b : ℝ) :
    integral f a b = ∫ t in a..b, f t := by
  rcases le_total a b with e | e
  · exact Classes.bridge e h.continuousOn
  · rw [integral_swap, Classes.bridge e h.continuousOn, intervalIntegral.integral_symm a b, neg_neg]

/-! ### Lower and upper sums -/

/-- The two pieces from `0` to `1` and from `1` to `4`. -/
def cutAtOne : Defs.Partition 0 4 :=
  (Defs.Partition.one (show (0 : ℝ) < 1 by norm_num)).join (.one (by norm_num))

theorem square_mono {x y : ℝ} (h : 0 ≤ x) : MonotoneOn (fun t : ℝ => t ^ 2) (Icc x y) :=
  fun _ hs _ _ st => pow_le_pow_left₀ (h.trans hs.1) st 2

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/two-sums`. For `f(x) = x²`, cut into the
pieces from `0` to `1` and from `1` to `4`, the lower sum is `3` and the upper sum is `49`. The lowest
and highest values are `0` and `1` on the first piece, `1` and `16` on the second. The function is
integrable from `0` to `4`, and its integral `64/3` lies between the two sums. -/
theorem two_sums :
    (lower (fun x => x ^ 2) cutAtOne = 3 ∧ upper (fun x => x ^ 2) cutAtOne = 49) ∧
    (IsLeast ((fun x : ℝ => x ^ 2) '' Icc 0 1) 0 ∧ IsGreatest ((fun x : ℝ => x ^ 2) '' Icc 0 1) 1 ∧
      IsLeast ((fun x : ℝ => x ^ 2) '' Icc 1 4) 1 ∧
      IsGreatest ((fun x : ℝ => x ^ 2) '' Icc 1 4) 16) ∧
    Integrable (fun x => x ^ 2) 0 4 ∧ integral (fun x => x ^ 2) 0 4 = 64 / 3 ∧
    (3 : ℝ) < 64 / 3 ∧ (64 / 3 : ℝ) < 49 := by
  have a := least_of_mono zero_le_one (square_mono (y := 1) le_rfl)
  have b := greatest_of_mono zero_le_one (square_mono (y := 1) le_rfl)
  have c := least_of_mono (show (1 : ℝ) ≤ 4 by norm_num) (square_mono (y := 4) zero_le_one)
  have d := greatest_of_mono (show (1 : ℝ) ≤ 4 by norm_num) (square_mono (y := 4) zero_le_one)
  norm_num at a b c d
  have k : Continuous fun x : ℝ => x ^ 2 := by fun_prop
  refine ⟨⟨?_, ?_⟩, ⟨a, b, c, d⟩, Classes.continuous (by norm_num) k.continuousOn, ?_, by norm_num,
    by norm_num⟩
  · change lo _ 0 1 * (1 - 0) + lo _ 1 4 * (4 - 1) = 3
    rw [lo_eq a, lo_eq c]; norm_num
  · change hi _ 0 1 * (1 - 0) + hi _ 1 4 * (4 - 1) = 49
    rw [hi_eq b, hi_eq d]; norm_num
  · rw [integral_eq_of_continuous k, integral_pow]; norm_num

/-- `EqualPieces w n p` says that the cutting `p` has exactly `n` pieces and each has the width `w`. -/
inductive EqualPieces (w : ℝ) : ℕ → {a b : ℝ} → Defs.Partition a b → Prop
  | one {a b : ℝ} (h : a < b) (e : b - a = w) : EqualPieces w 1 (.one h)
  | join {a d b : ℝ} {m n : ℕ} {p : Defs.Partition a d} {q : Defs.Partition d b} :
      EqualPieces w m p → EqualPieces w n q → EqualPieces w (m + n) (p.join q)

/-- `n` pieces of the width `w` cover the length `n w`. -/
theorem EqualPieces.length {w : ℝ} {n : ℕ} {a b : ℝ} {p : Defs.Partition a b}
    (h : EqualPieces w n p) : b - a = n * w := by
  induction h with
  | one _ e => simpa using e
  | join _ _ k l => push_cast; linarith

/-- A cutting has at least one piece. -/
theorem EqualPieces.pos {w : ℝ} {n : ℕ} {a b : ℝ} {p : Defs.Partition a b}
    (h : EqualPieces w n p) : 0 < n := by
  induction h with
  | one _ _ => exact one_pos
  | join _ _ k _ => omega

/-- The column of boxes: for a function that never falls and pieces of the width `w` the two sums
differ by the whole rise times `w`. -/
theorem EqualPieces.column {w : ℝ} {n : ℕ} {a b : ℝ} {p : Defs.Partition a b}
    (h : EqualPieces w n p) {f : ℝ → ℝ} (m : MonotoneOn f (Icc a b)) :
    upper f p - lower f p = (f b - f a) * w := by
  induction h with
  | @one x y e k =>
    change hi f x y * (y - x) - lo f x y * (y - x) = _
    rw [hi_eq (greatest_of_mono e.le m), lo_eq (least_of_mono e.le m), k]; ring
  | @join x d y _ _ p q _ _ k l =>
    have A := k (m.mono (Icc_subset_Icc le_rfl q.lt.le))
    have B := l (m.mono (Icc_subset_Icc p.lt.le le_rfl))
    change upper f p + upper f q - (lower f p + lower f q) = _
    linarith

/-- For every `n ≥ 1` one can cut into `n` pieces of equal width. -/
theorem exists_equalPieces {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∀ a b : ℝ, b - a = (n + 1 : ℕ) * w → ∃ p : Defs.Partition a b, EqualPieces w (n + 1) p := by
  induction n with
  | zero =>
    intro a b e
    norm_num at e
    exact ⟨_, .one (by linarith) e⟩
  | succ n ih =>
    intro a b e
    push_cast at e
    obtain ⟨p, hp⟩ := ih a (b - w) (by push_cast; linarith)
    exact ⟨_, hp.join (.one (by linarith) (by ring))⟩

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/how-many-pieces`. Let `f` never fall from
`0` to `3`, with `f(0) = 2` and `f(3) = 12`. For every cutting into `n` pieces of equal width the width
is `3/n` and the sums differ by `30/n`, which is the whole rise `10` times `3/n`. So they differ by `3`
for `n = 10`, and `300` is the smallest `n ≥ 1` for which they differ by at most `1/10`: they do so
exactly if `n ≥ 300`. On each piece the lowest value is at the left end and the highest at the right
end, so the box of each piece begins at the height at which the one before ended. For every `n ≥ 1`
there is such a cutting, and there is such a function. -/
theorem how_many_pieces :
    (∀ f : ℝ → ℝ, MonotoneOn f (Icc 0 3) → f 0 = 2 → f 3 = 12 →
      (∀ (w : ℝ) (p : Defs.Partition 0 3), EqualPieces w 10 p → upper f p - lower f p = 3) ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ ∀ (w : ℝ) (p : Defs.Partition 0 3), EqualPieces w n p →
        upper f p - lower f p ≤ 1 / 10} 300 ∧
      (∀ (w : ℝ) (n : ℕ) (p : Defs.Partition 0 3), EqualPieces w n p →
        w = 3 / n ∧ f 3 - f 0 = 10 ∧ upper f p - lower f p = 10 * (3 / n) ∧
        upper f p - lower f p = 30 / n ∧ (upper f p - lower f p ≤ 1 / 10 ↔ 300 ≤ n)) ∧
      ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 3 → lo f x y = f x ∧ hi f x y = f y) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ (w : ℝ) (p : Defs.Partition 0 3), EqualPieces w n p) ∧
    ∃ f : ℝ → ℝ, MonotoneOn f (Icc 0 3) ∧ f 0 = 2 ∧ f 3 = 12 := by
  have ex : ∀ n : ℕ, 1 ≤ n → ∃ (w : ℝ) (p : Defs.Partition 0 3), EqualPieces w n p := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    obtain ⟨p, hp⟩ := exists_equalPieces (w := 3 / (k + 1 : ℕ)) (by positivity) k 0 3
      (by field_simp; ring)
    exact ⟨_, p, hp⟩
  refine ⟨fun f m h0 h3 => ?_, ex, fun x => 2 + 10 / 3 * x, ?_, by norm_num, by norm_num⟩
  · have key : ∀ (w : ℝ) (n : ℕ) (p : Defs.Partition 0 3), EqualPieces w n p →
        w = 3 / n ∧ f 3 - f 0 = 10 ∧ upper f p - lower f p = 10 * (3 / n) ∧
        upper f p - lower f p = 30 / n ∧ (upper f p - lower f p ≤ 1 / 10 ↔ 300 ≤ n) := by
      intro w n p h
      have n0 : (0 : ℝ) < n := by exact_mod_cast h.pos
      have hw : w = 3 / n := by rw [eq_div_iff n0.ne']; linarith [h.length]
      have c : upper f p - lower f p = 30 / n := by rw [h.column m, h0, h3, hw]; ring
      refine ⟨hw, by rw [h0, h3]; norm_num, by rw [c]; ring, c, ?_⟩
      rw [c, div_le_iff₀ n0]
      constructor
      · intro k; exact_mod_cast (show (300 : ℝ) ≤ n by linarith)
      · intro k
        have : (300 : ℝ) ≤ n := by exact_mod_cast k
        linarith
    refine ⟨fun w p h => ?_, ⟨⟨by norm_num, fun w p h => (key w _ p h).2.2.2.2.2 le_rfl⟩, ?_⟩, key,
      fun x y hx e hy => ?_⟩
    · rw [(key w _ p h).2.2.2.1]; norm_num
    · rintro n ⟨hn, H⟩
      obtain ⟨w, p, h⟩ := ex n hn
      exact (key w n p h).2.2.2.2.1 (H w p h)
    · have m' := m.mono (Icc_subset_Icc hx hy)
      exact ⟨lo_eq (least_of_mono e.le m'), hi_eq (greatest_of_mono e.le m')⟩
  · intro x _ y _ e
    change 2 + 10 / 3 * x ≤ 2 + 10 / 3 * y
    linarith

/-- `0` for `x < 1/3`, and `1` for `x ≥ 1/3`. -/
noncomputable def oneJump (x : ℝ) : ℝ := if x < 1 / 3 then 0 else 1

/-- `1000` at `x = 1/2`, and `0` elsewhere. -/
noncomputable def oneNeedle (x : ℝ) : ℝ := if x = 1 / 2 then 1000 else 0

open Classical in
/-- `x` if `x` is a fraction of whole numbers, and `0` if not. -/
noncomputable def onlyFractions (x : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = x then x else 0

/-- The whole part of `1/x`, turned over. By `stairs_eq` this is `1/n` for `1/(n+1) < x ≤ 1/n`. -/
noncomputable def stairs (x : ℝ) : ℝ := 1 / (⌊1 / x⌋₊ : ℝ)

theorem stairs_zero : stairs 0 = 0 := by simp [stairs]

theorem stairs_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (l : 1 / ((n : ℝ) + 1) < x) (r : x ≤ 1 / n) :
    stairs x = 1 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have x0 : 0 < x := lt_trans (by positivity) l
  have : ⌊1 / x⌋₊ = n := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨(le_one_div x0 n0).1 r, (one_div_lt (by positivity) x0).1 l⟩
  rw [stairs, this]

/-- Every `x` with `0 < x ≤ 1` lies on one of the stairs. -/
theorem exists_stair {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 1 / ((n : ℝ) + 1) < x ∧ x ≤ 1 / n := by
  have a : 1 ≤ ⌊1 / x⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ h0]; linarith)
  have n0 : (0 : ℝ) < ⌊1 / x⌋₊ := by exact_mod_cast a
  refine ⟨_, a, ?_, ?_⟩
  · exact (one_div_lt h0 (by positivity)).1 (Nat.lt_floor_add_one _)
  · exact (le_one_div n0 h0).1 (Nat.floor_le (by positivity))

theorem stairs_mono : MonotoneOn stairs (Icc 0 1) := by
  intro x hx y hy e
  rcases hx.1.eq_or_lt with rfl | x0
  · rw [stairs_zero]; unfold stairs; positivity
  · have y0 := x0.trans_le e
    have a : 1 ≤ ⌊1 / y⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ y0]; linarith [hy.2])
    unfold stairs
    apply one_div_le_one_div_of_le (by exact_mod_cast a)
    exact_mod_cast Nat.floor_le_floor (one_div_le_one_div_of_le x0 e)

/-- Between the points `1/n` the stairs are level, so they are continuous there. -/
theorem stairs_continuousAt {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (h : ∀ n : ℕ, 1 ≤ n → x ≠ 1 / n) :
    ContinuousAt stairs x := by
  obtain ⟨n, hn, l, r⟩ := exists_stair h0 h1
  have : stairs =ᶠ[𝓝 x] fun _ => 1 / (n : ℝ) := by
    filter_upwards [Ioo_mem_nhds l (r.lt_of_ne (h n hn))] with y hy
    exact stairs_eq hn hy.1 hy.2.le
  exact continuousAt_const.congr this.symm

theorem oneJump_mono : MonotoneOn oneJump (Icc 0 1) := by
  intro x _ y _ e
  unfold oneJump
  split_ifs <;> linarith

/-- A piece around `1/2` from `l` to `r`, and one piece on each side. -/
noncomputable def around {l r : ℝ} (h0 : 0 < l) (h : l < r) (h1 : r < 1) : Defs.Partition 0 1 :=
  ((Defs.Partition.one h0).join (.one h)).join (.one h1)

theorem oneNeedle_sums {l r : ℝ} (h0 : 0 < l) (hl : l < 1 / 2) (hr : 1 / 2 < r) (h1 : r < 1) :
    lower oneNeedle (around h0 (hl.trans hr) h1) = 0 ∧
      upper oneNeedle (around h0 (hl.trans hr) h1) = 1000 * (r - l) := by
  have nn : ∀ t, 0 ≤ oneNeedle t := fun t => by unfold oneNeedle; split_ifs <;> norm_num
  have le : ∀ t, oneNeedle t ≤ 1000 := fun t => by unfold oneNeedle; split_ifs <;> norm_num
  have z : ∀ t, t ≠ 1 / 2 → oneNeedle t = 0 := fun t ht => ite_eq_right ht
  have flat : ∀ x y : ℝ, x ≤ y → (∀ t ∈ Icc x y, t ≠ 1 / 2) →
      lo oneNeedle x y = 0 ∧ hi oneNeedle x y = 0 := fun x y e H =>
    ⟨lo_eq ⟨⟨x, left_mem_Icc.2 e, z x (H x (left_mem_Icc.2 e))⟩, by
        rintro _ ⟨t, _, rfl⟩; exact nn t⟩,
      hi_eq ⟨⟨x, left_mem_Icc.2 e, z x (H x (left_mem_Icc.2 e))⟩, by
        rintro _ ⟨t, ht, rfl⟩; exact (z t (H t ht)).le⟩⟩
  have A := flat 0 l h0.le (fun t ht => by have := ht.2; intro e; linarith)
  have B := flat r 1 h1.le (fun t ht => by have := ht.1; intro e; linarith)
  have C : lo oneNeedle l r = 0 := lo_eq ⟨⟨l, left_mem_Icc.2 (hl.trans hr).le, z l hl.ne⟩, by
    rintro _ ⟨t, _, rfl⟩; exact nn t⟩
  have D : hi oneNeedle l r = 1000 := hi_eq ⟨⟨1 / 2, ⟨hl.le, hr.le⟩, ite_eq_left rfl⟩, by
    rintro _ ⟨t, _, rfl⟩; exact le t⟩
  constructor
  · change lo oneNeedle 0 l * (l - 0) + lo oneNeedle l r * (r - l) + lo oneNeedle r 1 * (1 - r) = 0
    rw [A.1, B.1, C]; ring
  · change hi oneNeedle 0 l * (l - 0) + hi oneNeedle l r * (r - l) + hi oneNeedle r 1 * (1 - r) = _
    rw [A.2, B.2, D]; ring

theorem oneNeedle_integrable : Integrable oneNeedle 0 1 := by
  refine ⟨⟨1000, fun t _ => by unfold oneNeedle; split_ifs <;> norm_num⟩, fun ε E => ?_⟩
  let d := min (1 / 4) (ε / 4000)
  have d0 : 0 < d := lt_min (by norm_num) (by positivity)
  have d1 : d ≤ 1 / 4 := min_le_left _ _
  have d2 : d ≤ ε / 4000 := min_le_right _ _
  obtain ⟨L, U⟩ := oneNeedle_sums (l := 1 / 2 - d) (r := 1 / 2 + d) (by linarith) (by linarith)
    (by linarith) (by linarith)
  exact ⟨_, by rw [L, U]; linarith⟩

theorem onlyFractions_bounds {t : ℝ} (h : 0 ≤ t) : 0 ≤ onlyFractions t ∧ onlyFractions t ≤ t := by
  unfold onlyFractions; split_ifs <;> simp [h]

theorem onlyFractions_bounded : Bounded onlyFractions 0 1 :=
  ⟨1, fun _ ht => by
    obtain ⟨a, b⟩ := onlyFractions_bounds ht.1
    rw [abs_of_nonneg a]; exact b.trans ht.2⟩

/-- On each piece the least upper bound is the right end. -/
theorem onlyFractions_isLUB {x y : ℝ} (hx : 0 ≤ x) (e : x < y) :
    IsLUB (onlyFractions '' Icc x y) y := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    exact (onlyFractions_bounds (hx.trans ht.1)).2.trans ht.2
  · intro u hu
    by_contra! k
    obtain ⟨q, l, r⟩ := exists_rat_btwn (max_lt k e)
    obtain ⟨l₁, l₂⟩ := max_lt_iff.1 l
    have := hu (mem_image_of_mem onlyFractions (show (q : ℝ) ∈ Icc x y from ⟨l₂.le, r.le⟩))
    rw [onlyFractions, ite_eq_left ⟨q, rfl⟩] at this
    linarith

theorem onlyFractions_isGLB {x y : ℝ} (hx : 0 ≤ x) (e : x < y) :
    IsLeast (onlyFractions '' Icc x y) 0 := by
  obtain ⟨t, T, l, r⟩ := exists_irrational_btwn e
  refine ⟨⟨t, ⟨l.le, r.le⟩, ite_eq_right fun ⟨q, h⟩ => T.ne_rat q h.symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (onlyFractions_bounds (hx.trans hu.1)).1

theorem onlyFractions_sums {a b : ℝ} (p : Defs.Partition a b) (ha : 0 ≤ a) :
    lower onlyFractions p = 0 ∧ upper onlyFractions p = upper (fun x => x) p := by
  induction p with
  | @one x y e =>
    have g := greatest_of_mono (f := fun x : ℝ => x) e.le (monotone_id.monotoneOn _)
    constructor
    · change lo onlyFractions x y * (y - x) = 0
      rw [lo_eq (onlyFractions_isGLB ha e), zero_mul]
    · change hi onlyFractions x y * (y - x) = hi (fun x => x) x y * (y - x)
      rw [hi_eq g, hi, (onlyFractions_isLUB ha e).sSup_eq]
  | @join x d y p q l r =>
    obtain ⟨A, B⟩ := l ha
    obtain ⟨C, D⟩ := r (ha.trans p.lt.le)
    exact ⟨by change lower onlyFractions p + lower onlyFractions q = 0; rw [A, C, add_zero],
      by change upper onlyFractions p + upper onlyFractions q = upper _ p + upper _ q; rw [B, D]⟩

theorem area_under_x : integral (fun x => x) 0 1 = 1 / 2 := by
  rw [integral_eq_of_continuous continuous_id', integral_id]; norm_num

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/which-are-integrable`. From `0` to `1` the
first, the second and the fourth function are integrable, and the third is not. (The fourth is defined
with the whole part of `1/x`. It has the value `1/n` for `1/(n+1) < x ≤ 1/n` and `0` at `0`, and these
places are all numbers from `0` to `1`.) The first and the fourth never fall. If `1/2` lies inside the
piece from `l` to `r`, and there is one more piece on each side, the sums of the second are `0` and
`1000 (r - l)`. The stairs jump only at points `1/n`, and only finitely many of these have at least a
given distance from `0`. For the third function every lower sum is `0`, on each piece the least upper
bound is the right end, and every upper sum is at least the area `1/2` under `x`. -/
theorem which_are_integrable :
    (Integrable oneJump 0 1 ∧ Integrable oneNeedle 0 1 ∧ ¬ Integrable onlyFractions 0 1 ∧
      Integrable stairs 0 1) ∧
    (stairs 0 = 0 ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 / ((n : ℝ) + 1) < x → x ≤ 1 / n → stairs x = 1 / n) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 → ∃ n : ℕ, 1 ≤ n ∧ 1 / ((n : ℝ) + 1) < x ∧ x ≤ 1 / n) ∧
    (MonotoneOn oneJump (Icc 0 1) ∧ MonotoneOn stairs (Icc 0 1)) ∧
    (∀ (l r : ℝ) (h0 : 0 < l) (hl : l < 1 / 2) (hr : 1 / 2 < r) (h1 : r < 1),
      lower oneNeedle (around h0 (hl.trans hr) h1) = 0 ∧
      upper oneNeedle (around h0 (hl.trans hr) h1) = 1000 * (r - l)) ∧
    ((∀ x : ℝ, 0 < x → x ≤ 1 → (∀ n : ℕ, 1 ≤ n → x ≠ 1 / n) → ContinuousAt stairs x) ∧
      ∀ ε : ℝ, 0 < ε → {n : ℕ | 1 ≤ n ∧ ε ≤ 1 / (n : ℝ)}.Finite) ∧
    (∀ p : Defs.Partition 0 1, lower onlyFractions p = 0 ∧
      integral (fun x => x) 0 1 ≤ upper onlyFractions p) ∧
    integral (fun x => x) 0 1 = 1 / 2 ∧
    ∀ x y : ℝ, 0 ≤ x → x < y → IsLUB (onlyFractions '' Icc x y) y := by
  have sums : ∀ p : Defs.Partition 0 1, lower onlyFractions p = 0 ∧
      integral (fun x => x) 0 1 ≤ upper onlyFractions p := fun p => by
    obtain ⟨A, B⟩ := onlyFractions_sums p le_rfl
    refine ⟨A, B ▸ (enclosure ?_ p).2⟩
    exact Classes.cb continuous_id'.continuousOn zero_lt_one
  refine ⟨⟨Classes.increasing zero_lt_one oneJump_mono, oneNeedle_integrable, fun h => ?_,
    Classes.increasing zero_lt_one stairs_mono⟩,
    ⟨stairs_zero, fun _ hn _ l r => stairs_eq hn l r, fun _ => exists_stair⟩,
    ⟨oneJump_mono, stairs_mono⟩, fun _ _ h0 hl hr h1 => oneNeedle_sums h0 hl hr h1,
    ⟨fun _ => stairs_continuousAt, fun ε E => ?_⟩, sums, area_under_x,
    fun _ _ => onlyFractions_isLUB⟩
  · obtain ⟨p, hp⟩ := h.2 (1 / 2) (by norm_num)
    obtain ⟨A, B⟩ := sums p
    rw [area_under_x] at B
    linarith
  · refine (finite_Iic ⌊1 / ε⌋₊).subset fun n hn => ?_
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    exact Nat.le_floor ((le_one_div E n0).1 hn.2)

/-! ### The end moves -/

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/slopes-of-areas`. For every function `f`
that is continuous on the whole line with `f(2) = 5` and `f(4) = 3` the three slopes at `2` are `5`,
`-5` and `12`. At every `x` they are `f(x)`, `-f(x)` and `f(x²) · 2x`. There is such a function. -/
theorem slopes_of_areas :
    (∀ f : ℝ → ℝ, Continuous f → f 2 = 5 → f 4 = 3 →
      HasDerivAt (fun x => integral f 0 x) 5 2 ∧
      HasDerivAt (fun x => integral f x 7) (-5) 2 ∧
      HasDerivAt (fun x => integral f 0 (x ^ 2)) 12 2) ∧
    (∀ f : ℝ → ℝ, Continuous f → ∀ x : ℝ,
      HasDerivAt (fun x => integral f 0 x) (f x) x ∧
      HasDerivAt (fun x => integral f x 7) (-f x) x ∧
      HasDerivAt (fun x => integral f 0 (x ^ 2)) (f (x ^ 2) * (2 * x)) x) ∧
    ∃ f : ℝ → ℝ, Continuous f ∧ f 2 = 5 ∧ f 4 = 3 := by
  have gen : ∀ f : ℝ → ℝ, Continuous f → ∀ x : ℝ,
      HasDerivAt (fun x => integral f 0 x) (f x) x ∧
      HasDerivAt (fun x => integral f x 7) (-f x) x ∧
      HasDerivAt (fun x => integral f 0 (x ^ 2)) (f (x ^ 2) * (2 * x)) x := by
    intro f h x
    have A : ∀ a y : ℝ, HasDerivAt (fun x => integral f a x) (f y) y := fun a y => by
      simp only [integral_eq_of_continuous h]
      exact (h.integral_hasStrictDerivAt a y).hasDerivAt
    refine ⟨A 0 x, ?_, ?_⟩
    · have : (fun x => integral f x 7) = fun x => -integral f 7 x := funext fun _ => integral_swap
      rw [this]
      exact (A 7 x).fun_neg
    · have := (A 0 (x ^ 2)).comp x (hasDerivAt_pow 2 x)
      norm_num at this
      exact this
  refine ⟨fun f h h2 h4 => ?_, gen, fun x => 7 - x, by fun_prop, by norm_num, by norm_num⟩
  obtain ⟨a, b, c⟩ := gen f h 2
  rw [h2] at a b
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num, h4, show (3 : ℝ) * (2 * 2) = 12 by norm_num] at c
  exact ⟨a, b, c⟩

/-- `0` for `t < 1`, and `1` for `t ≥ 1`. -/
noncomputable def jumpAtOne (t : ℝ) : ℝ := if t < 1 then 0 else 1

theorem jumpAtOne_mono : Monotone jumpAtOne := by
  intro x y e
  unfold jumpAtOne
  split_ifs <;> linarith

theorem jumpAtOne_area {x : ℝ} (hx : 0 ≤ x) :
    integral jumpAtOne 0 x = ∫ t in (0 : ℝ)..x, jumpAtOne t := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · exact integral_eq (Classes.increasing h (jumpAtOne_mono.monotoneOn _))
      jumpAtOne_mono.intervalIntegrable

theorem jumpAtOne_before {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : integral jumpAtOne 0 x = 0 := by
  rw [jumpAtOne_area h0, intervalIntegral.integral_congr_Ioo_of_le h0 (g := fun _ => 0)
    fun t ht => show jumpAtOne t = 0 from ite_eq_left (ht.2.trans_le h1)]
  simp

theorem jumpAtOne_after {x : ℝ} (h1 : 1 ≤ x) : integral jumpAtOne 0 x = x - 1 := by
  have a := jumpAtOne_before zero_le_one le_rfl
  rw [jumpAtOne_area zero_le_one] at a
  rw [jumpAtOne_area (zero_le_one.trans h1), ← intervalIntegral.integral_add_adjacent_intervals
    (jumpAtOne_mono.intervalIntegrable (a := 0) (b := 1)) jumpAtOne_mono.intervalIntegrable, a,
    intervalIntegral.integral_congr_Ioo_of_le h1 (g := fun _ => 1)
      fun t ht => show jumpAtOne t = 1 from ite_eq_right (not_lt.2 ht.1.le)]
  simp

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/area-of-a-jump`. Let `f(t) = 0` for `t < 1`
and `f(t) = 1` for `t ≥ 1`. It is integrable from `0` to every `x > 0`. The area `F(x)` from `0` to `x`
is `0` for `0 ≤ x ≤ 1` and `x - 1` for `x ≥ 1`. It is continuous at `1` and at every `x ≥ 0`. It does
not jump from `0` to `1` at `1`: it is `0` at `1` and comes to `0` from both sides, and a strip of the
width `y - x` never has more area than `y - x`. It has no slope at `1`, because the slope from the left
is `0` and the slope from the right is `1`. Its slope is `0` before `1` and `1` after it, and
`F(3) = 2`. -/
theorem area_of_a_jump :
    (ContinuousAt (fun x => integral jumpAtOne 0 x) 1 ∧
      ¬ (Tendsto (fun x => integral jumpAtOne 0 x) (𝓝[<] 1) (𝓝 0) ∧
        (integral jumpAtOne 0 1 = 1 ∨
          Tendsto (fun x => integral jumpAtOne 0 x) (𝓝[>] 1) (𝓝 1))) ∧
      ¬ DifferentiableAt ℝ (fun x => integral jumpAtOne 0 x) 1 ∧
      integral jumpAtOne 0 3 = 2) ∧
    ((∀ x : ℝ, 0 < x → Integrable jumpAtOne 0 x) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → integral jumpAtOne 0 x = 0) ∧
      (∀ x : ℝ, 1 ≤ x → integral jumpAtOne 0 x = x - 1)) ∧
    ContinuousOn (fun x => integral jumpAtOne 0 x) (Ici 0) ∧
    (∀ x y : ℝ, 0 ≤ x → x ≤ y →
      integral jumpAtOne 0 y - integral jumpAtOne 0 x ∈ Icc 0 (y - x)) ∧
    (∀ x : ℝ, 0 < x → x < 1 → HasDerivAt (fun x => integral jumpAtOne 0 x) 0 x) ∧
    (∀ x : ℝ, 1 < x → HasDerivAt (fun x => integral jumpAtOne 0 x) 1 x) ∧
    HasDerivWithinAt (fun x => integral jumpAtOne 0 x) 0 (Iic 1) 1 ∧
    HasDerivWithinAt (fun x => integral jumpAtOne 0 x) 1 (Ici 1) 1 := by
  have F : ∀ x : ℝ, 0 ≤ x → integral jumpAtOne 0 x = max 0 (x - 1) := by
    intro x h0
    rcases le_total x 1 with h | h
    · rw [jumpAtOne_before h0 h, max_eq_left (by linarith)]
    · rw [jumpAtOne_after h, max_eq_right (by linarith)]
  have C : ContinuousOn (fun x => integral jumpAtOne 0 x) (Ici 0) :=
    (show Continuous fun x : ℝ => max 0 (x - 1) by fun_prop).continuousOn.congr fun x hx => F x hx
  have c1 := C.continuousAt (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have one0 := jumpAtOne_before zero_le_one le_rfl
  have dl : HasDerivWithinAt (fun x => integral jumpAtOne 0 x) 0 (Iic 1) 1 := by
    refine (hasDerivWithinAt_const (1 : ℝ) (Iic 1) (0 : ℝ)).congr_of_eventuallyEq ?_ one0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x h1 h0
    exact jumpAtOne_before h0 h1
  have dr : HasDerivWithinAt (fun x => integral jumpAtOne 0 x) 1 (Ici 1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).sub_const 1).hasDerivWithinAt.congr
      (fun x h => jumpAtOne_after h) (jumpAtOne_after le_rfl)
  refine ⟨⟨c1, ?_, fun d => ?_, by rw [jumpAtOne_after (by norm_num)]; norm_num⟩,
    ⟨fun x h => Classes.increasing h (jumpAtOne_mono.monotoneOn _), fun _ => jumpAtOne_before,
      fun _ => jumpAtOne_after⟩, C, fun x y h0 e => ?_, fun x h0 h1 => ?_, fun x h1 => ?_, dl, dr⟩
  · rintro ⟨-, h | h⟩
    · rw [one0] at h; exact zero_ne_one h
    · have := tendsto_nhds_unique h (c1.tendsto.mono_left nhdsWithin_le_nhds)
      rw [one0] at this
      exact one_ne_zero this
  · have a := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ d.hasDerivAt.hasDerivWithinAt dl
    have b := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ d.hasDerivAt.hasDerivWithinAt dr
    linarith
  · rw [F x h0, F y (h0.trans e)]
    constructor <;> rcases le_total x 1 with h | h <;> rcases le_total y 1 with k | k <;>
      simp only [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h),
        max_eq_left (sub_nonpos.2 k), max_eq_right (sub_nonneg.2 k)] <;> linarith
  · refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy
    exact jumpAtOne_before hy.1.le hy.2.le
  · refine ((hasDerivAt_id' x).sub_const 1).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy
    exact jumpAtOne_after (le_of_lt hy)

/-! ### From slope to change -/

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/three-areas`. The three functions are
integrable, and the integrals are `8`, `0` and `6`. The functions `x³`, `x⁴/4` and `-12/x` have the
slopes `3x²`, `x³` and, for `x ≠ 0`, `12/x²`, and the integrals are their changes `2³ - 0`, `0` and
`-6 + 12`. -/
theorem three_areas :
    (integral (fun x => 3 * x ^ 2) 0 2 = 8 ∧ integral (fun x => x ^ 3) (-1) 1 = 0 ∧
      integral (fun x => 12 / x ^ 2) 1 2 = 6) ∧
    (Integrable (fun x => 3 * x ^ 2) 0 2 ∧ Integrable (fun x => x ^ 3) (-1) 1 ∧
      Integrable (fun x => 12 / x ^ 2) 1 2) ∧
    ((∀ x : ℝ, HasDerivAt (fun x => x ^ 3) (3 * x ^ 2) x) ∧
      (∀ x : ℝ, HasDerivAt (fun x => x ^ 4 / 4) (x ^ 3) x) ∧
      ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => -(12 / x)) (12 / x ^ 2) x) ∧
    ((2 : ℝ) ^ 3 - 0 ^ 3 = 8 ∧ (1 : ℝ) ^ 4 / 4 = (-1) ^ 4 / 4 ∧
      -(12 / (2 : ℝ)) - -(12 / 1) = -6 + 12) := by
  have d₁ : ∀ x : ℝ, HasDerivAt (fun x => x ^ 3) (3 * x ^ 2) x := fun x => by
    simpa using hasDerivAt_pow 3 x
  have d₂ : ∀ x : ℝ, HasDerivAt (fun x => x ^ 4 / 4) (x ^ 3) x := fun x => by
    convert (hasDerivAt_pow 4 x).div_const 4 using 1
    norm_num
  have d₃ : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => -(12 / x)) (12 / x ^ 2) x := fun x hx => by
    have := ((hasDerivAt_inv hx).const_mul 12).fun_neg
    rwa [show -(12 * -(x ^ 2)⁻¹) = 12 / x ^ 2 by ring] at this
  have i₁ : Integrable (fun x => 3 * x ^ 2) 0 2 :=
    Classes.continuous (by norm_num) (by fun_prop)
  have i₂ : Integrable (fun x => x ^ 3) (-1) 1 :=
    Classes.continuous (by norm_num) (by fun_prop)
  have nz : ∀ x ∈ Icc (1 : ℝ) 2, x ≠ 0 := fun x hx => (one_pos.trans_le hx.1).ne'
  have i₃ : Integrable (fun x => 12 / x ^ 2) 1 2 := Classes.continuous (by norm_num)
    (fun x hx => ((continuousAt_const (y := (12 : ℝ))).div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (nz x hx))).continuousWithinAt)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨i₁, i₂, i₃⟩, ⟨d₁, d₂, d₃⟩, by norm_num, by norm_num, by norm_num⟩
  · rw [Fundamental.second i₁ (fun x => x ^ 3) fun x _ => (d₁ x).hasDerivWithinAt]; norm_num
  · rw [Fundamental.second i₂ (fun x => x ^ 4 / 4) fun x _ => (d₂ x).hasDerivWithinAt]; norm_num
  · rw [Fundamental.second i₃ (fun x => -(12 / x)) fun x hx => (d₃ x (nz x hx)).hasDerivWithinAt]; norm_num

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/only-the-slope`. If `F` and `G` have the
same slope at every point, then `F(10) - F(3) = G(10) - G(3)`: the slopes determine this difference. It
is enough that they have the same slopes at the points from `3` to `10`. Two such functions on the line
differ by a constant. The value `F(10)` is not determined: for every number `c` some function has the
slopes of `F` and the value `c` at `10`. If the slope is integrable from `3` to `10`, then the difference
is the integral of the slope. -/
theorem only_the_slope :
    (∀ F G f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) → (∀ x, HasDerivAt G (f x) x) →
      F 10 - F 3 = G 10 - G 3 ∧ ∃ c : ℝ, ∀ x, F x = G x + c) ∧
    (∀ F G f : ℝ → ℝ, (∀ x ∈ Icc (3 : ℝ) 10, HasDerivWithinAt F (f x) (Icc 3 10) x) →
      (∀ x ∈ Icc (3 : ℝ) 10, HasDerivWithinAt G (f x) (Icc 3 10) x) →
      F 10 - F 3 = G 10 - G 3) ∧
    (∀ F f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) → ∀ c : ℝ,
      ∃ G : ℝ → ℝ, (∀ x, HasDerivAt G (f x) x) ∧ G 10 = c) ∧
    ∀ F f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) → Integrable f 3 10 →
      integral f 3 10 = F 10 - F 3 := by
  refine ⟨fun F G f hF hG => ?_, fun F G f hF hG => ?_, fun F f hF c => ?_, fun F f hF i =>
    Fundamental.second i F fun x _ => (hF x).hasDerivWithinAt⟩
  · have z : ∀ x, HasDerivAt (fun x => F x - G x) 0 x := fun x => by
      simpa using (hF x).fun_sub (hG x)
    have k := is_const_of_deriv_eq_zero (fun x => (z x).differentiableAt) fun x => (z x).deriv
    have k' : ∀ x y, F x - G x = F y - G y := k
    exact ⟨by linarith [k' 10 3], F 0 - G 0, fun x => by linarith [k' x 0]⟩
  · have z : ∀ x ∈ Icc (3 : ℝ) 10, HasDerivWithinAt (fun x => F x - G x) 0 (Icc 3 10) x :=
      fun x hx => by simpa using (hF x hx).fun_sub (hG x hx)
    have k := (convex_Icc (3 : ℝ) 10).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) z
      (fun _ _ => by simp) (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
    rw [zero_mul, norm_le_zero_iff] at k
    linarith
  · exact ⟨fun x => F x + (c - F 10), fun x => (hF x).add_const _, by ring⟩

/-- The way travelled by a point that goes back and forth: up on the first part, down on the second. -/
theorem variation_up_down {s : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (up : MonotoneOn s (Icc a b)) (down : AntitoneOn s (Icc b c)) :
    eVariationOn s (Icc a c) = ENNReal.ofReal ((s b - s a) + (s b - s c)) := by
  have neg : eVariationOn s (Icc b c) = eVariationOn (fun x => -s x) (Icc b c) := by
    simp only [eVariationOn, edist_neg_neg]
  have A := up.eVariationOn_eq (left_mem_Icc.2 ab) (right_mem_Icc.2 ab)
  have B := MonotoneOn.eVariationOn_eq (f := fun x => -s x) down.neg (left_mem_Icc.2 bc)
    (right_mem_Icc.2 bc)
  have J := eVariationOn.Icc_add_Icc s (s := univ) ab bc (mem_univ b)
  simp only [inter_self, univ_inter] at A B J
  rw [← J, neg, A, B, ← ENNReal.ofReal_add
    (sub_nonneg.2 (up (left_mem_Icc.2 ab) (right_mem_Icc.2 ab) ab))
    (by linarith [down (left_mem_Icc.2 bc) (right_mem_Icc.2 bc) bc])]
  congr 1; ring

/-- Drill `dev.ana.integral.fundamental-one.broken-milometer/speed-below-zero`. Let `s(t)` be the height
of a lift with the speed `6 - 2t` at every time `t` from `0` to `6`. After `6` seconds it is `0` metres
higher than at the start, and it has travelled `18` metres: this is the variation of `s`, the least
upper bound of the sums of its changes, all counted as positive, and also the integral of the absolute
value of the speed, while the integral of the speed is `0`. The height above the start is `6t - t²`. The
speed is positive before `3` and negative after it, the lift rises for the first `3` seconds, to `9`
metres, and comes down for the next `3`. There is such a motion. -/
theorem speed_below_zero :
    (∀ s : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 6, HasDerivWithinAt s (6 - 2 * t) (Icc 0 6) t) →
      s 6 - s 0 = 0 ∧ eVariationOn s (Icc 0 6) = 18 ∧
      (∀ t ∈ Icc (0 : ℝ) 6, s t - s 0 = 6 * t - t ^ 2) ∧
      s 3 - s 0 = 18 - 9 ∧ StrictMonoOn s (Icc 0 3) ∧ StrictAntiOn s (Icc 3 6)) ∧
    (integral (fun t => 6 - 2 * t) 0 6 = 0 ∧ integral (fun t => |6 - 2 * t|) 0 6 = 18) ∧
    ((∀ t : ℝ, t < 3 → 0 < 6 - 2 * t) ∧ ∀ t : ℝ, 3 < t → 6 - 2 * t < 0) ∧
    ∃ s : ℝ → ℝ, ∀ t : ℝ, HasDerivAt s (6 - 2 * t) t := by
  have d : ∀ t : ℝ, HasDerivAt (fun t => 6 * t - t ^ 2) (6 - 2 * t) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul 6).fun_sub (hasDerivAt_pow 2 t)
  have c : Continuous fun t : ℝ => 6 - 2 * t := by fun_prop
  have i : ∀ a b : ℝ, a < b → integral (fun t => 6 - 2 * t) a b =
      (6 * b - b ^ 2) - (6 * a - a ^ 2) := fun a b e =>
    Fundamental.second (Classes.continuous e c.continuousOn) _ fun t _ => (d t).hasDerivWithinAt
  refine ⟨fun s hs => ?_, ⟨by rw [i 0 6 (by norm_num)]; norm_num, ?_⟩,
    ⟨fun t h => by linarith, fun t h => by linarith⟩, _, d⟩
  · have H : ∀ t ∈ Icc (0 : ℝ) 6, s t - s 0 = 6 * t - t ^ 2 := by
      obtain ⟨k, K⟩ := (Fundamental.antiderivative (show (0 : ℝ) < 6 by norm_num)
        c.continuousOn).2.1 s _ hs fun t _ => (d t).hasDerivWithinAt
      intro t ht
      have a := K t ht
      have b := K 0 (left_mem_Icc.2 (by norm_num))
      norm_num at a b
      linarith
    have up : StrictMonoOn s (Icc 0 3) := fun x hx y hy e => by
      have a := H x ⟨hx.1, hx.2.trans (by norm_num)⟩
      have b := H y ⟨hy.1, hy.2.trans (by norm_num)⟩
      nlinarith [hx.2, hy.2]
    have down : StrictAntiOn s (Icc 3 6) := fun x hx y hy e => by
      have a := H x ⟨le_trans (by norm_num) hx.1, hx.2⟩
      have b := H y ⟨le_trans (by norm_num) hy.1, hy.2⟩
      nlinarith [hx.1, hy.1]
    have h3 := H 3 (by constructor <;> norm_num)
    have h6 := H 6 (by constructor <;> norm_num)
    norm_num at h3 h6
    refine ⟨by linarith, ?_, H, by linarith, up, down⟩
    rw [variation_up_down (b := 3) (by norm_num) (by norm_num) up.monotoneOn down.antitoneOn,
      show s 3 - s 0 + (s 3 - s 6) = 18 by linarith]
    norm_num
  · have ca : Continuous fun t : ℝ => |6 - 2 * t| := c.abs
    have I := Classes.continuous (show (0 : ℝ) < 6 by norm_num) ca.continuousOn
    rw [(Rules.splitAtPoint (show (0 : ℝ) < 3 by norm_num) (by norm_num) I.1).2 I,
      Fundamental.second (F := fun t => 6 * t - t ^ 2)
        (Classes.continuous (by norm_num) ca.continuousOn) fun t ht => by
          rw [abs_of_nonneg (by linarith [ht.2])]; exact (d t).hasDerivWithinAt,
      Fundamental.second (F := fun t => -(6 * t - t ^ 2))
        (Classes.continuous (by norm_num) ca.continuousOn) fun t ht => by
          rw [abs_of_nonpos (by linarith [ht.1])]; exact (d t).fun_neg.hasDerivWithinAt]
    norm_num

end Arche.Drills.Items.BrokenMilometer
