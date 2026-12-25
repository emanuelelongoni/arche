import Arche.Lessons.First.L2Nearest.Projection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The inner product `∫_{-1}^1 f g` on the real polynomials: `1, x, x² - 1/3, x³ - (3/5) x` are
perpendicular, and the parts subtracted are the nearest polynomials of smaller degree. -/

namespace Arche.Lessons.First.L2Nearest.Polynomials
open Polynomial Projection

/-- `⟨f, g⟩ = ∫_{-1}^1 f(x) g(x) dx`. -/
noncomputable def ip (f g : ℝ[X]) : ℝ := ∫ t in (-1 : ℝ)..1, f.eval t * g.eval t

lemma integrable (f g : ℝ[X]) :
    IntervalIntegrable (fun t => f.eval t * g.eval t) MeasureTheory.volume (-1) 1 :=
  (f.continuous.mul g.continuous).intervalIntegrable _ _

lemma ip_comm (f g : ℝ[X]) : ip f g = ip g f := by simp only [ip, mul_comm]

lemma ip_add (f g h : ℝ[X]) : ip (f + g) h = ip f h + ip g h := by
  rw [ip, ip, ip, ← intervalIntegral.integral_add (integrable f h) (integrable g h)]
  simp only [eval_add, add_mul]

lemma ip_smul (a : ℝ) (f g : ℝ[X]) : ip (a • f) g = a * ip f g := by
  rw [ip, ip, ← intervalIntegral.integral_const_mul]
  simp only [eval_smul, smul_eq_mul, mul_assoc]

lemma ip_nonneg (f : ℝ[X]) : 0 ≤ ip f f :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => mul_self_nonneg _

/-- A polynomial with `∫ f² = 0` is `0` on the whole interval, so it is the zero polynomial. -/
lemma ip_definite (f : ℝ[X]) (h : ip f f = 0) : f = 0 := by
  have on (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : f.eval t = 0 := by
    by_contra h0
    have pos : 0 < ip f f :=
      intervalIntegral.integral_pos (by norm_num) (f.continuous.mul f.continuous).continuousOn
        (fun _ _ => mul_self_nonneg _) ⟨t, ht, mul_self_pos.mpr h0⟩
    exact pos.ne' h
  exact eq_zero_of_infinite_isRoot f
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht => on t ht)

/-- The bracket as an inner product in the sense of Mathlib. -/
@[instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ ℝ[X] where
  inner := ip
  conj_inner_symm f g := ip_comm g f
  re_inner_nonneg := ip_nonneg
  add_left := ip_add
  smul_left f g r := ip_smul r f g
  definite := ip_definite

noncomputable local instance : NormedAddCommGroup ℝ[X] := core.toNormedAddCommGroup
noncomputable local instance : InnerProductSpace ℝ ℝ[X] := InnerProductSpace.ofCore core.toCore

lemma br_eq (f g : ℝ[X]) : br ℝ f g = ip f g := ip_comm g f

lemma norm_sq (f : ℝ[X]) : ‖f‖ ^ 2 = ip f f := by
  rw [← real_inner_self_eq_norm_sq]; rfl

/-- The integral of `x^{2m}` is `2/(2m+1)`. -/
lemma even_power (m : ℕ) : ∫ t in (-1 : ℝ)..1, t ^ (2 * m) = 2 / (2 * m + 1) := by
  rw [integral_pow, one_pow, Odd.neg_one_pow ⟨m, rfl⟩]
  push_cast
  ring

/-- The integral of an odd power is `0`. -/
lemma odd_power (m : ℕ) : ∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) = 0 := by
  rw [integral_pow, one_pow, Even.neg_one_pow ⟨m + 1, by ring⟩]
  simp

lemma ip_pow (a b : ℕ) : ip (X ^ a) (X ^ b) = ∫ t in (-1 : ℝ)..1, t ^ (a + b) := by
  simp only [ip, eval_pow, eval_X, pow_add]

lemma ip_even (a b m : ℕ) (h : a + b = 2 * m) : ip (X ^ a) (X ^ b) = 2 / (2 * m + 1) := by
  rw [ip_pow, h, even_power]

lemma ip_odd (a b m : ℕ) (h : a + b = 2 * m + 1) : ip (X ^ a) (X ^ b) = 0 := by
  rw [ip_pow, h, odd_power]

lemma ip_sub (f g h : ℝ[X]) : ip (f - g) h = ip f h - ip g h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, ip_add, ip_smul]; ring

lemma ip_sub_right (f g h : ℝ[X]) : ip h (f - g) = ip h f - ip h g := by
  rw [ip_comm, ip_sub, ip_comm f, ip_comm g]

lemma ip_smul_right (a : ℝ) (f g : ℝ[X]) : ip f (a • g) = a * ip f g := by
  rw [ip_comm, ip_smul, ip_comm]

/-- `p = x² - 1/3`, perpendicular to `1` and `x`. -/
noncomputable def second : ℝ[X] := X ^ 2 - (1 / 3 : ℝ) • X ^ 0
/-- `q = x³ - (3/5) x`, perpendicular to `1`, `x` and `x²`. -/
noncomputable def third : ℝ[X] := X ^ 3 - (3 / 5 : ℝ) • X ^ 1

lemma second_perp : ip second (X ^ 0) = 0 ∧ ip second (X ^ 1) = 0 := by
  rw [second, ip_sub, ip_sub, ip_smul, ip_smul, ip_even 2 0 1 rfl, ip_even 0 0 0 rfl,
    ip_odd 2 1 1 rfl, ip_odd 0 1 0 rfl]
  norm_num

lemma third_perp : ip third (X ^ 0) = 0 ∧ ip third (X ^ 1) = 0 ∧ ip third (X ^ 2) = 0 := by
  rw [third, ip_sub, ip_sub, ip_sub, ip_smul, ip_smul, ip_smul, ip_odd 3 0 1 rfl,
    ip_odd 1 0 0 rfl, ip_even 3 1 2 rfl, ip_even 1 1 1 rfl, ip_odd 3 2 2 rfl, ip_odd 1 2 1 rfl]
  norm_num

/-- What is perpendicular to `1, x, …, x^{n-1}` is perpendicular to all polynomials of degree
smaller than `n`. -/
lemma perp_degree {n : ℕ} {f : ℝ[X]} (h : ∀ i < n, ip f (X ^ i) = 0) :
    f ∈ perp (degreeLT ℝ n) := by
  classical
  intro g hg
  rw [degreeLT_eq_span_X_pow] at hg
  rw [br_eq, ip_comm]
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    rw [ip_comm]
    exact h i (Finset.mem_range.mp hi)
  | zero => simp [ip]
  | add a b _ _ ha hb => rw [ip_add, ha, hb, add_zero]
  | smul a b _ hb => rw [ip_smul, hb, mul_zero]

/-- The nearest point, read from `foot_nearest` (part (b) of lin.nearest.projection) and written
with integrals. -/
lemma nearest {n : ℕ} {f p : ℝ[X]} (hp : p ∈ degreeLT ℝ n)
    (h : ∀ i < n, ip (f - p) (X ^ i) = 0) (g : ℝ[X]) (hg : g ∈ degreeLT ℝ n) :
    ip (f - p) (f - p) ≤ ip (f - g) (f - g) ∧
      (ip (f - g) (f - g) ≤ ip (f - p) (f - p) → g = p) := by
  obtain ⟨h1, h2⟩ := foot_nearest hp (perp_degree h)
  rw [← norm_sq, ← norm_sq]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) (h1 g hg) 2,
    fun hle => h2 g hg (le_of_sq_le_sq hle (norm_nonneg _))⟩

lemma dist_third : ip third third = 2 / 7 - 6 / 25 := by
  rw [third, ip_sub, ip_sub_right, ip_sub_right, ip_smul, ip_smul, ip_smul_right, ip_smul_right,
    ip_even 3 3 3 rfl, ip_even 3 1 2 rfl, ip_even 1 3 2 rfl, ip_even 1 1 1 rfl]
  norm_num

/-- lin.nearest.eg-polynomials: the inner product, the perpendicular polynomials and the nearest
polynomials. The square of the distance of `f` and `g` is `∫_{-1}^1 (f - g)²`. -/
theorem polynomials :
    -- an inner product
    ((∀ f g, ip f g = ip g f) ∧ (∀ f g h, ip (f + g) h = ip f h + ip g h) ∧
      (∀ (a : ℝ) f g, ip (a • f) g = a * ip f g) ∧ (∀ f, 0 ≤ ip f f) ∧
      ∀ f, ip f f = 0 → f = 0) ∧
    -- the integrals of the powers
    ((∀ m : ℕ, ∫ t in (-1 : ℝ)..1, t ^ (2 * m + 1) = 0) ∧
      ∀ m : ℕ, ∫ t in (-1 : ℝ)..1, t ^ (2 * m) = 2 / (2 * m + 1)) ∧
    -- perpendicular polynomials
    ((ip 1 X = 0 ∧ ip 1 1 = 2 ∧ ip X X = 2 / 3) ∧
      (ip (X ^ 2) 1 = 2 / 3 ∧ ip (X ^ 2) X = 0 ∧ ip (X ^ 2) 1 / ip 1 1 = 1 / 3) ∧
      (ip (X ^ 2 - C (1 / 3)) 1 = 0 ∧ ip (X ^ 2 - C (1 / 3)) X = 0) ∧
      (ip (X ^ 3) 1 = 0 ∧ ip (X ^ 3) (X ^ 2 - C (1 / 3)) = 0 ∧ ip (X ^ 3) X = 2 / 5 ∧
        ip (X ^ 3) X / ip X X = 3 / 5) ∧
      ip (X ^ 3 - C (3 / 5) * X) 1 = 0 ∧ ip (X ^ 3 - C (3 / 5) * X) X = 0 ∧
        ip (X ^ 3 - C (3 / 5) * X) (X ^ 2) = 0) ∧
    -- nearest polynomials
    (∀ a b : ℝ,
      (∫ t in (-1 : ℝ)..1, (t ^ 2 - 1 / 3) ^ 2) ≤ (∫ t in (-1 : ℝ)..1, (t ^ 2 - (a + b * t)) ^ 2) ∧
      ((∫ t in (-1 : ℝ)..1, (t ^ 2 - (a + b * t)) ^ 2) ≤ (∫ t in (-1 : ℝ)..1, (t ^ 2 - 1 / 3) ^ 2) →
        a = 1 / 3 ∧ b = 0)) ∧
    (∀ g : ℝ[X], g.natDegree ≤ 2 →
      (∫ t in (-1 : ℝ)..1, (t ^ 3 - 3 / 5 * t) ^ 2) ≤ (∫ t in (-1 : ℝ)..1, (t ^ 3 - g.eval t) ^ 2) ∧
      ((∫ t in (-1 : ℝ)..1, (t ^ 3 - g.eval t) ^ 2) ≤ (∫ t in (-1 : ℝ)..1, (t ^ 3 - 3 / 5 * t) ^ 2) →
        g = C (3 / 5) * X)) ∧
    (∫ t in (-1 : ℝ)..1, (t ^ 3 - 3 / 5 * t) ^ 2) = 2 / 7 - 6 / 25 ∧ (2 / 7 - 6 / 25 : ℝ) = 8 / 175 := by
  have s2 : (X ^ 2 - C (1 / 3) : ℝ[X]) = second := by
    rw [second, smul_eq_C_mul, pow_zero, mul_one]
  have s3 : (X ^ 3 - C (3 / 5) * X : ℝ[X]) = third := by rw [third, smul_eq_C_mul, pow_one]
  have e00 := ip_even 0 0 0 rfl
  have e01 := ip_odd 0 1 0 rfl
  have e11 := ip_even 1 1 1 rfl
  have e20 := ip_even 2 0 1 rfl
  have e21 := ip_odd 2 1 1 rfl
  have e30 := ip_odd 3 0 1 rfl
  have e31 := ip_even 3 1 2 rfl
  have p2 := second_perp
  have p3 := third_perp
  have q2 : ip (X ^ 3) second = 0 := by
    rw [second, ip_sub_right, ip_smul_right, ip_odd 3 2 2 rfl, e30]; norm_num
  simp only [pow_zero, pow_one] at e00 e01 e11 e20 e21 e30 e31 p2 p3
  -- squares of distances as integrals
  have d2 (a b : ℝ) : ip (X ^ 2 - (C a + C b * X)) (X ^ 2 - (C a + C b * X)) =
      ∫ t in (-1 : ℝ)..1, (t ^ 2 - (a + b * t)) ^ 2 := by simp [ip, sq]
  have d2' : ip second second = ∫ t in (-1 : ℝ)..1, (t ^ 2 - 1 / 3) ^ 2 := by
    rw [← s2]; simp [ip, sq]
  have d3 (g : ℝ[X]) : ip (X ^ 3 - g) (X ^ 3 - g) =
      ∫ t in (-1 : ℝ)..1, (t ^ 3 - g.eval t) ^ 2 := by simp only [ip, sq, eval_sub, eval_pow, eval_X]
  have d3' : ip third third = ∫ t in (-1 : ℝ)..1, (t ^ 3 - 3 / 5 * t) ^ 2 := by
    rw [← s3, d3]; simp
  rw [s2, s3]
  refine ⟨⟨ip_comm, ip_add, ip_smul, ip_nonneg, ip_definite⟩, ⟨odd_power, even_power⟩,
    ⟨⟨e01, by rw [e00]; norm_num, by rw [e11]; norm_num⟩,
      ⟨by rw [e20]; norm_num, e21, by rw [e20, e00]; norm_num⟩, p2,
      ⟨e30, q2, by rw [e31]; norm_num, by rw [e31, e11]; norm_num⟩, p3⟩,
    fun a b => ?_, fun g hg => ?_, by rw [← d3', dist_third], by norm_num⟩
  · have line (a b : ℝ) : (C a + C b * X : ℝ[X]) ∈ degreeLT ℝ 2 := by
      rw [mem_degreeLT, add_comm]
      exact degree_linear_lt
    have hp : ((1 / 3 : ℝ) • X ^ 0 : ℝ[X]) ∈ degreeLT ℝ 2 := by
      simpa [smul_eq_C_mul] using line (1 / 3) 0
    have key := nearest (f := X ^ 2) hp (fun i hi => by
      interval_cases i
      exacts [second_perp.1, second_perp.2]) _ (line a b)
    rw [d2, show X ^ 2 - (1 / 3 : ℝ) • X ^ 0 = second from rfl, d2'] at key
    refine ⟨key.1, fun hle => ?_⟩
    have eq := key.2 hle
    have c0 := congrArg (fun f : ℝ[X] => f.coeff 0) eq
    have c1 := congrArg (fun f : ℝ[X] => f.coeff 1) eq
    simp [coeff_one] at c0 c1
    exact ⟨by rw [c0]; norm_num, c1⟩
  · have mem (g : ℝ[X]) (hg : g.natDegree ≤ 2) : g ∈ degreeLT ℝ 3 :=
      mem_degreeLT.mpr (lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hg) (by norm_num))
    have hp : ((3 / 5 : ℝ) • X ^ 1 : ℝ[X]) ∈ degreeLT ℝ 3 :=
      mem _ ((natDegree_smul_le _ _).trans (by simp))
    have key := nearest (f := X ^ 3) hp (fun i hi => by
      interval_cases i
      exacts [third_perp.1, third_perp.2.1, third_perp.2.2]) g (mem g hg)
    rw [show X ^ 3 - (3 / 5 : ℝ) • X ^ 1 = third from rfl, d3', d3] at key
    refine ⟨key.1, fun hle => ?_⟩
    rw [key.2 hle, smul_eq_C_mul, pow_one]

end Arche.Lessons.First.L2Nearest.Polynomials
