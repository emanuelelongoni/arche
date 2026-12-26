import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-!
Certificates for the treatise "Coming back" (`film`), first part: the rule, its two directions, the
waves' numbers, and the pictures made of grains. The second part, about areas and averages, is
`ComingBack2.lean`.

By the owner's ruling of 25 December 2026 these certificates say that the sentences are true. They
use Mathlib freely and do not follow the proofs of the text.
-/

namespace Arche.Developments.Treatises.ComingBack

open Matrix Function Filter Topology

/-! ### The rule -/

/-- The square with opposite sides glued: a point is a pair of numbers, each of which counts only
modulo `1`. -/
abbrev Square := UnitAddCircle × UnitAddCircle

/-- The rule `(x,y) ↦ (2x+y, x+y)` on the square. -/
def rule (p : Square) : Square := (2 • p.1 + p.2, p.1 + p.2)

/-- The rule `(x,y) ↦ (x-y, 2y-x)`. -/
def undo (p : Square) : Square := (p.1 - p.2, 2 • p.2 - p.1)

/-- "The point `(x,y)` goes to `(2x+y, x+y)`, and of each coordinate only the part after the decimal
point is kept." -/
theorem rule_keeps_fractions (x y : ℝ) :
    rule ((x : UnitAddCircle), (y : UnitAddCircle)) =
      (((Int.fract (2 * x + y) : ℝ) : UnitAddCircle), ((Int.fract (x + y) : ℝ) : UnitAddCircle)) := by
  simp [rule, two_mul, two_nsmul]

/-- "And the rule can be undone, by `(x,y) ↦ (x-y, 2y-x)`." -/
theorem rule_undone : LeftInverse undo rule ∧ RightInverse undo rule := by
  constructor <;> intro p <;> ext <;> simp only [rule, undo] <;> abel

/-- "The opposite sides of the square belong together, so nothing is torn": the rule and its inverse
are continuous on the glued square. -/
theorem nothing_torn : Continuous rule ∧ Continuous undo := by
  constructor
  · unfold rule; fun_prop
  · unfold undo; fun_prop

/-- The matrix of the rule. -/
def M : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- "The determinant `2·1-1·1` is `1`." -/
theorem det_M : M.det = 1 := by decide

/-! ### Driven apart -/

/-- The factor `(3+√5)/2`. -/
noncomputable def stretch : ℝ := (3 + √5) / 2

/-- The slope `(√5-1)/2`. -/
noncomputable def slope : ℝ := (√5 - 1) / 2

/-- The rule for differences, in the real plane. -/
def move (d : ℝ × ℝ) : ℝ × ℝ := (2 * d.1 + d.2, d.1 + d.2)

/-- The first direction. -/
noncomputable def long : ℝ × ℝ := (1, slope)

/-- The second direction, at a right angle to the first. -/
noncomputable def short : ℝ × ℝ := (-slope, 1)

/-- The part of a difference in the first direction. -/
noncomputable def part (d : ℝ × ℝ) : ℝ := (d.1 + slope * d.2) / (1 + slope ^ 2)

lemma sqrt5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

lemma slope_sq : slope ^ 2 = 1 - slope := by unfold slope; nlinarith [sqrt5]

lemma stretch_eq : stretch = 2 + slope := by unfold stretch slope; ring

lemma slope_pos : 0 < slope := by
  have : 1 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold slope; linarith

lemma sqrt5_bounds : 2.236067977 < √5 ∧ √5 < 2.236067978 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- "`(3+√5)/2 = 2.618…`" -/
theorem stretch_value : 2.618 < stretch ∧ stretch < 2.619 := by
  obtain ⟨h, h'⟩ := sqrt5_bounds
  unfold stretch; constructor <;> linarith

/-- "After ten steps this part is `15 000` times as large": the factor lies between 15126 and 15127. -/
theorem ten_steps : 15126 < stretch ^ 10 ∧ stretch ^ 10 < 15127 := by
  have h2 : stretch ^ 2 = 3 * stretch - 1 := by rw [stretch_eq]; nlinarith [slope_sq]
  have h10 : stretch ^ 10 = 6765 * stretch - 2584 := by
    have h4 : stretch ^ 4 = 21 * stretch - 8 := by
      rw [show stretch ^ 4 = (stretch ^ 2) ^ 2 by ring, h2]; nlinarith
    have h8 : stretch ^ 8 = 987 * stretch - 377 := by
      rw [show stretch ^ 8 = (stretch ^ 4) ^ 2 by ring, h4]; nlinarith
    rw [show stretch ^ 10 = stretch ^ 8 * stretch ^ 2 by ring, h8, h2]; nlinarith
  obtain ⟨h, h'⟩ := sqrt5_bounds
  rw [h10]; unfold stretch; constructor <;> linarith

/-- "It has two directions of its own. Along one it stretches by `(3+√5)/2`, along the other it
shrinks by the same factor." -/
theorem two_directions : move long = stretch • long ∧ move short = stretch⁻¹ • short := by
  have hs := slope_sq
  have inv : stretch⁻¹ = 1 - slope := by
    apply inv_eq_of_mul_eq_one_right; rw [stretch_eq]; nlinarith
  constructor
  · ext <;> simp only [move, long, stretch_eq, Prod.smul_mk, smul_eq_mul] <;> nlinarith
  · rw [inv]; ext <;> simp only [move, short, Prod.smul_mk, smul_eq_mul] <;> nlinarith

lemma move_add (a b : ℝ × ℝ) : move (a + b) = move a + move b := by
  ext <;> simp [move] <;> ring

lemma move_smul (c : ℝ) (a : ℝ × ℝ) : move (c • a) = c • move a := by
  ext <;> simp [move] <;> ring

/-- Every difference is the sum of a part in the first direction and a part in the second. -/
theorem parts (d : ℝ × ℝ) : d = part d • long + ((d.2 - slope * d.1) / (1 + slope ^ 2)) • short := by
  have : (1 + slope ^ 2) ≠ 0 := by positivity
  ext <;> simp only [part, long, short, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> ring

/-- After `n` steps the part in the first direction has been multiplied by `((3+√5)/2)^n`. -/
theorem part_grows (n : ℕ) (d : ℝ × ℝ) : part (move^[n] d) = stretch ^ n * part d := by
  have one (d : ℝ × ℝ) : part (move d) = stretch * part d := by
    have : (1 + slope ^ 2) ≠ 0 := by positivity
    unfold part move; field_simp; rw [stretch_eq]
    linear_combination (-d.2) * slope_sq
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', one, ih, pow_succ]; ring

/-- "Almost every small difference has a part in the first direction": the differences that have none
form a set of area zero in the plane. -/
theorem almost_every_difference : ∀ᵐ d : ℝ × ℝ, part d ≠ 0 := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + slope • LinearMap.snd ℝ ℝ ℝ
  have : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have h := MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) (by
    intro h
    have : ((1, 0) : ℝ × ℝ) ∈ LinearMap.ker L := h ▸ trivial
    simp [L] at this)
  rw [MeasureTheory.ae_iff]
  convert h using 2
  ext d
  have : (1 + slope ^ 2) ≠ 0 := by positivity
  simp [part, L, this]

lemma rule_coe (d : ℝ × ℝ) : rule ((d.1 : UnitAddCircle), (d.2 : UnitAddCircle)) =
    (((move d).1 : UnitAddCircle), ((move d).2 : UnitAddCircle)) := by
  simp [rule, move, two_mul, two_nsmul]

lemma rule_iter_coe (n : ℕ) (d : ℝ × ℝ) : rule^[n] ((d.1 : UnitAddCircle), (d.2 : UnitAddCircle)) =
    (((move^[n] d).1 : UnitAddCircle), ((move^[n] d).2 : UnitAddCircle)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, rule_coe, iterate_succ_apply']

lemma move_ten (x y : ℝ) : move^[10] (x, y) = (10946 * x + 6765 * y, 6765 * x + 4181 * y) := by
  simp only [iterate_succ_apply, iterate_zero_apply, move]
  ext <;> simp only <;> ring

/-- "So whoever knows the start only to four digits knows nothing after ten steps", in this sense:
if of `x` and `y` only four digits are known, the first coordinate after ten steps can still be any
number, and so can the second. (Not every pair is possible: the possible points lie on a thin strip.) -/
theorem four_digits (a b : ℝ) (c : UnitAddCircle) :
    (∃ x ∈ Set.Ico a (a + 1 / 10 ^ 4), ∃ y ∈ Set.Ico b (b + 1 / 10 ^ 4),
      (rule^[10] ((x : UnitAddCircle), (y : UnitAddCircle))).1 = c) ∧
    (∃ x ∈ Set.Ico a (a + 1 / 10 ^ 4), ∃ y ∈ Set.Ico b (b + 1 / 10 ^ 4),
      (rule^[10] ((x : UnitAddCircle), (y : UnitAddCircle))).2 = c) := by
  have key (u v e : ℝ) (hu : 0 < u) (hv : 0 < v) (h : 10 ^ 4 < u + v) (hc : (e : UnitAddCircle) = c) :
      ∃ x ∈ Set.Ico a (a + 1 / 10 ^ 4), ∃ y ∈ Set.Ico b (b + 1 / 10 ^ 4),
        ((u * x + v * y : ℝ) : UnitAddCircle) = c := by
    let t := Int.fract (e - (u * a + v * b))
    have t0 : 0 ≤ t := Int.fract_nonneg _
    have t1 : t < 1 := Int.fract_lt_one _
    have hs : t / (u + v) < 1 / 10 ^ 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hs0 : 0 ≤ t / (u + v) := by positivity
    refine ⟨a + t / (u + v), ⟨by linarith, by linarith⟩, b + t / (u + v),
      ⟨by linarith, by linarith⟩, ?_⟩
    have : u * (a + t / (u + v)) + v * (b + t / (u + v)) = e - ⌊e - (u * a + v * b)⌋ := by
      have : t = e - (u * a + v * b) - ⌊e - (u * a + v * b)⌋ := rfl
      field_simp; rw [this]; ring
    rw [this, ← hc]; simp
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective c
  have it (x y : ℝ) := (rule_iter_coe 10 (x, y)).trans (by rw [move_ten])
  constructor
  · obtain ⟨x, hx, y, hy, h⟩ := key 10946 6765 e (by norm_num) (by norm_num) (by norm_num) rfl
    exact ⟨x, hx, y, hy, by simpa only [it] using h⟩
  · obtain ⟨x, hx, y, hy, h⟩ := key 6765 4181 e (by norm_num) (by norm_num) (by norm_num) rfl
    exact ⟨x, hx, y, hy, by simpa only [it] using h⟩

/-- "Its slope is `(√5-1)/2`, an irrational number." -/
theorem slope_irrational : Irrational slope := by
  have h : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have := (h.sub_ratCast 1).div_ratCast (q := 2) (by norm_num)
  simpa [slope] using this

/-- The line through the point `p` in the first direction, wound round the square. -/
noncomputable def line (p : Square) (t : ℝ) : Square := (p.1 + (t : ℝ), p.2 + (t * slope : ℝ))

/-- "So a line in this direction never closes": it does not come to the same point twice. -/
theorem line_never_closes (p : Square) : Injective (line p) := by
  intro s t h
  simp only [line, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h1, h2⟩ := h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1 h2
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  simp only [zsmul_eq_mul, mul_one] at hm hn
  by_contra hne
  have hm0 : (m : ℝ) ≠ 0 := by rw [hm]; exact sub_ne_zero.mpr hne
  apply slope_irrational
  refine ⟨(n : ℚ) / m, ?_⟩
  push_cast
  rw [div_eq_iff hm0, hn, hm]; ring

/-- "It winds round the square for ever, and comes near every point." -/
theorem line_near_every_point (p : Square) : DenseRange (line p) := by
  intro q
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (q.1 - p.1)
  have ht : ((t : ℝ) : UnitAddCircle) = q.1 - p.1 := ht
  have d : DenseRange (· • (slope : UnitAddCircle) : ℤ → UnitAddCircle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using slope_irrational)
  have d' := d (q.2 - p.2 - ((t * slope : ℝ) : UnitAddCircle))
  have c : Continuous fun z : UnitAddCircle => ((q.1, p.2 + ((t * slope : ℝ) : UnitAddCircle) + z) : Square) := by
    fun_prop
  have := map_mem_closure (t := Set.range (line p)) c d' (by
    rintro _ ⟨k, rfl⟩
    refine ⟨t + k, ?_⟩
    simp only [line, add_mul, AddCircle.coe_add, ht]
    ext
    · simp only [← add_assoc, add_sub_cancel]
      simp
    · simp only [add_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul])
  simpa using this

/-! ### Pictures made of grains -/

/-- A picture with `N` grains to a side: `N·N` places, each coordinate counted modulo `N`. -/
abbrev Grid (N : ℕ) := ZMod N × ZMod N

/-- What the rule does to the places of the grains. -/
def grains (N : ℕ) (p : Grid N) : Grid N := (2 * p.1 + p.2, p.1 + p.2)

/-- The grain `(a,b)` sits at the point `(a/N, b/N)` of the square, and there the rule is the same. -/
theorem grains_in_square (N : ℕ) [NeZero N] (p : Grid N) :
    (ZMod.toAddCircle (grains N p).1, ZMod.toAddCircle (grains N p).2) =
      rule (ZMod.toAddCircle p.1, ZMod.toAddCircle p.2) := by
  simp [grains, rule, two_mul, two_nsmul]

/-- "This picture has `199·199 = 39 601` grains, and the rule only changes their places." -/
theorem number_of_grains : Fintype.card (Grid 199) = 39601 ∧ ∀ N, Bijective (grains N) := by
  refine ⟨by simp [ZMod.card], fun N => bijective_iff_has_inverse.mpr
    ⟨fun p => (p.1 - p.2, 2 * p.2 - p.1), fun p => ?_, fun p => ?_⟩⟩ <;>
  ext <;> simp only [grains] <;> ring

/-- "There are finitely many ways to place them, so … the picture after `j-i` steps is the first one":
on every finite grid some step brings all grains back. -/
theorem some_step_brings_back (N : ℕ) [NeZero N] : ∃ n, 0 < n ∧ (grains N)^[n] = id := by
  let σ := Equiv.ofBijective _ (number_of_grains.2 N)
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have : ((σ ^ orderOf σ : Equiv.Perm (Grid N)) : Grid N → Grid N) = id := by
    rw [pow_orderOf_eq_one, Equiv.Perm.coe_one]
  rwa [Equiv.Perm.coe_pow] at this

/-- "Apply the rule `n` times, and the matrix is `(F(2n+1), F(2n); F(2n), F(2n-1))`", for `n ≥ 1`. -/
theorem power_fib {n : ℕ} (hn : 1 ≤ n) :
    M ^ n = !![(Nat.fib (2 * n + 1) : ℤ), Nat.fib (2 * n); Nat.fib (2 * n), Nat.fib (2 * n - 1)] := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ, ih, M]
    have e1 : 2 * (k + 1 + 1) + 1 = 2 * k + 1 + 2 + 2 := by ring
    have e2 : 2 * (k + 1 + 1) = 2 * k + 2 + 2 := by ring
    have e3 : 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 := by omega
    have e4 : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
    have e5 : 2 * (k + 1) = 2 * k + 2 := by ring
    have e6 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have a0 := Nat.fib_add_two (n := 2 * k)
    have a1 := Nat.fib_add_two (n := 2 * k + 1)
    have a2 := Nat.fib_add_two (n := 2 * k + 2)
    have a3 := Nat.fib_add_two (n := 2 * k + 1 + 2)
    rw [e1, e3, e2, e6, e4, e5]
    simp only [show 2 * k + 1 + 1 = 2 * k + 2 by ring, show 2 * k + 2 + 1 = 2 * k + 1 + 2 by ring,
      show 2 * k + 1 + 2 + 1 = 2 * k + 2 + 2 by ring] at *
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> omega

/-- `n` steps on the grid, by the matrix. -/
lemma grains_iter (N n : ℕ) (p : Grid N) : (grains N)^[n] p =
    (((M ^ n) 0 0 : ZMod N) * p.1 + ((M ^ n) 0 1 : ZMod N) * p.2,
     ((M ^ n) 1 0 : ZMod N) * p.1 + ((M ^ n) 1 1 : ZMod N) * p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ']
    ext <;> simp [grains, M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- "The cat is back when this is the identity modulo `199`", for every number of grains: all grains
are back after `n` steps exactly when `N` divides `F(2n)` and both neighbours of `F(2n)` leave the
remainder `1`. -/
theorem back_iff (N : ℕ) {n : ℕ} (hn : 1 ≤ n) : (grains N)^[n] = id ↔
    N ∣ Nat.fib (2 * n) ∧ Nat.fib (2 * n - 1) ≡ 1 [MOD N] ∧ Nat.fib (2 * n + 1) ≡ 1 [MOD N] := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  have h (p : Grid N) := grains_iter N n p
  simp only [power_fib hn, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_natCast] at h
  constructor
  · intro e
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [e, id, mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at h1 h2
    exact ⟨h1.2.symm, by simpa using h2.2.symm, by simpa using h1.1.symm⟩
  · rintro ⟨h0, h1, h2⟩
    funext p
    rw [h, h0, h1, h2]; simp

/-- "And `F₂₂ = 17711 = 89·199`, while `F₂₁ = 10946 = 55·199+1` and `F₂₃ = 28657 = 144·199+1`." -/
theorem fib_numbers : (Nat.fib 22 = 17711 ∧ 17711 = 89 * 199) ∧
    (Nat.fib 21 = 10946 ∧ 10946 = 55 * 199 + 1) ∧ (Nat.fib 23 = 28657 ∧ 28657 = 144 * 199 + 1) := by
  norm_num

/-- If step `n` brings all grains back, and no step `n/p` does for a prime `p` dividing `n`, then `n`
is the first step that brings them back. -/
lemma first_step {N n : ℕ} (hn : 0 < n) (h : (grains N)^[n] = id)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → (grains N)^[n / p] ≠ id) :
    IsLeast {k | 0 < k ∧ (grains N)^[k] = id} n := by
  let σ := Equiv.ofBijective _ (number_of_grains.2 N)
  have tr (k : ℕ) : σ ^ k = 1 ↔ (grains N)^[k] = id := by
    rw [← DFunLike.coe_injective.eq_iff, Equiv.Perm.coe_pow, Equiv.Perm.coe_one]; rfl
  have o : orderOf σ = n := orderOf_eq_of_pow_and_pow_div_prime ((tr n).2 h)
    fun p pp pd => (tr _).not.2 (hp p pp pd)
  exact ⟨⟨hn, h⟩, fun k ⟨k0, hk⟩ => o ▸ orderOf_le_of_pow_eq_one k0 ((tr k).2 hk)⟩

/-- "The cat returns so soon because `199` divides `F₂₂`, and both neighbours of `F₂₂` leave the
remainder `1`": with 199 grains to a side the first step that brings all grains back is the
eleventh. -/
theorem eleven : IsLeast {n | 0 < n ∧ (grains 199)^[n] = id} 11 := by
  refine first_step (by norm_num) ((back_iff _ (by norm_num)).2 (by norm_num [Nat.ModEq])) ?_
  intro p pp pd
  obtain rfl : p = 11 := (Nat.prime_dvd_prime_iff_eq pp (by norm_num)).1 pd
  rw [Ne, back_iff _ (by norm_num)]
  norm_num

/-- "With `144` grains to a side the picture is back after `12` steps", and not before. -/
theorem twelve : IsLeast {n | 0 < n ∧ (grains 144)^[n] = id} 12 := by
  refine first_step (by norm_num) ((back_iff _ (by norm_num)).2 (by norm_num [Nat.ModEq])) ?_
  intro p pp pd
  have : p ∈ Nat.primeFactors 12 := by simp [pp, pd]
  rw [show Nat.primeFactors 12 = {2, 3} by decide +kernel] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl <;> rw [Ne, back_iff _ (by norm_num)] <;> norm_num [Nat.ModEq]

/-- "With `200` grains it takes `150`", and not fewer. -/
theorem hundred_and_fifty : IsLeast {n | 0 < n ∧ (grains 200)^[n] = id} 150 := by
  refine first_step (by norm_num) ((back_iff _ (by norm_num)).2 (by norm_num [Nat.ModEq])) ?_
  intro p pp pd
  have : p ∈ Nat.primeFactors 150 := by simp [pp, pd]
  rw [show Nat.primeFactors 150 = {2, 3, 5} by decide +kernel] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl <;> rw [Ne, back_iff _ (by norm_num)] <;> norm_num [Nat.ModEq]

/-! ### The waves run away -/

/-- What the rule does to the pair of numbers of a wave: `(m,n)` goes to `(2m+n, m+n)`. -/
def pair (q : ℤ × ℤ) : ℤ × ℤ := (2 * q.1 + q.2, q.1 + q.2)

/-- "A pair of whole numbers never lies in one of the two special directions": apart from `(0,0)`, no
pair is moved to a multiple of itself. -/
theorem no_whole_pair_special {q : ℤ × ℤ} (h : q ≠ 0) (c : ℝ) :
    move (q.1, q.2) ≠ c • ((q.1 : ℝ), (q.2 : ℝ)) := by
  intro e
  simp only [move, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at e
  have e' : (q.1 : ℝ) ^ 2 - q.1 * q.2 - q.2 ^ 2 = 0 := by linear_combination (-(q.2:ℝ)) * e.1 + q.1 * e.2
  have h5 : (2 * q.1 - q.2) ^ 2 = 5 * q.2 ^ 2 := by
    have : (((2 * q.1 - q.2) ^ 2 : ℤ) : ℝ) = ((5 * q.2 ^ 2 : ℤ) : ℝ) := by
      push_cast; linear_combination 4 * e'
    exact_mod_cast this
  by_cases h2 : q.2 = 0
  · apply h; ext
    · simpa [h2] using h5
    · exact h2
  · have irr : Irrational √5 := by simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    apply irr
    refine ⟨|((2 * q.1 - q.2 : ℤ) : ℚ) / q.2|, ?_⟩
    have h2' : (q.2 : ℝ) ≠ 0 := by exact_mod_cast h2
    push_cast
    rw [← Real.sqrt_sq_eq_abs, div_pow]
    congr 1
    rw [div_eq_iff (by positivity)]
    have h6 := congrArg (Int.cast : ℤ → ℝ) h5
    push_cast at h6
    exact h6

lemma pair_injective : Injective pair := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [pair, Prod.mk.injEq] at h ⊢
  omega

lemma pair_iter (n : ℕ) (q : ℤ × ℤ) : pair^[n] q =
    ((M ^ n) 0 0 * q.1 + (M ^ n) 0 1 * q.2, (M ^ n) 1 0 * q.1 + (M ^ n) 1 1 * q.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ']
    ext <;> simp [pair, M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `F(2n+1) + F(2n-1) > 2`, and the determinant of the `n`-th power is `1`. -/
lemma power_facts {n : ℕ} (hn : 1 ≤ n) : 2 < (M ^ n) 0 0 + (M ^ n) 1 1 ∧
    (M ^ n) 0 0 * (M ^ n) 1 1 - (M ^ n) 0 1 * (M ^ n) 1 0 = 1 := by
  constructor
  · rw [power_fib hn]
    have h1 := Nat.fib_mono (show 3 ≤ 2 * n + 1 by omega)
    have h2 := Nat.fib_mono (show 1 ≤ 2 * n - 1 by omega)
    simp only [show Nat.fib 3 = 2 by rfl, Nat.fib_one] at h1 h2
    simp; omega
  · rw [← Matrix.det_fin_two, det_pow, det_M, one_pow]

lemma pair_not_back {q : ℤ × ℤ} (h : q ≠ 0) {n : ℕ} (hn : 1 ≤ n) : pair^[n] q ≠ q := by
  intro e
  rw [pair_iter] at e
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp e
  obtain ⟨t, d⟩ := power_facts hn
  simp only at h1 h2
  apply h
  have t' : 2 - (M ^ n) 0 0 - (M ^ n) 1 1 ≠ 0 := by omega
  ext
  · apply (mul_eq_zero.mp (?_ : (2 - (M ^ n) 0 0 - (M ^ n) 1 1) * q.1 = 0)).resolve_left t'
    linear_combination ((M ^ n) 1 1 - 1) * h1 - (M ^ n) 0 1 * h2 - q.1 * d
  · apply (mul_eq_zero.mp (?_ : (2 - (M ^ n) 0 0 - (M ^ n) 1 1) * q.2 = 0)).resolve_left t'
    linear_combination ((M ^ n) 0 0 - 1) * h2 - (M ^ n) 1 0 * h1 - q.2 * d

/-- "Apart from `(0,0)` each pair runs away for ever, and never comes to the same place twice": the
pairs `q`, `pair q`, `pair (pair q)`, … are all different, and leave every finite set for good. -/
theorem runs_away {q : ℤ × ℤ} (h : q ≠ 0) :
    Injective (fun k : ℕ => pair^[k] q) ∧ Tendsto (fun k : ℕ => pair^[k] q) atTop cofinite := by
  have inj : Injective (fun k : ℕ => pair^[k] q) := by
    intro i j e
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this e.symm (Ne.symm hne) (by omega)
    apply pair_not_back h (n := j - i) (by omega)
    apply pair_injective.iterate i
    rw [← iterate_add_apply, Nat.add_sub_cancel' hij.le]
    exact e.symm
  exact ⟨inj, by
    rw [← Nat.cofinite_eq_atTop]; exact inj.tendsto_cofinite⟩

/-- The inverse step on the numbers of a wave: `(m,n)` goes to `(m-n, 2n-m)`. -/
def pairBack (q : ℤ × ℤ) : ℤ × ℤ := (q.1 - q.2, 2 * q.2 - q.1)

lemma pair_pairBack (q : ℤ × ℤ) : pair (pairBack q) = q := by
  ext <;> simp only [pair, pairBack] <;> ring

/-- The pairs run away in the other direction as well. -/
theorem runs_away_back {q : ℤ × ℤ} (h : q ≠ 0) :
    Injective (fun k : ℕ => pairBack^[k] q) ∧
      Tendsto (fun k : ℕ => pairBack^[k] q) atTop cofinite := by
  have inv : LeftInverse pair pairBack := pair_pairBack
  have inj : Injective (fun k : ℕ => pairBack^[k] q) := by
    intro i j e
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this e.symm (Ne.symm hne) (by omega)
    apply pair_not_back h (n := j - i) (by omega)
    have e := congrArg pair^[j] e
    simp only [inv.iterate j q] at e
    rw [← Nat.sub_add_cancel hij.le, iterate_add_apply, inv.iterate i q] at e
    simpa using e
  exact ⟨inj, by rw [← Nat.cofinite_eq_atTop]; exact inj.tendsto_cofinite⟩

end Arche.Developments.Treatises.ComingBack
