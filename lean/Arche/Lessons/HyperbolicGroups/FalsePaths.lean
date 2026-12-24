import Arche.Lessons.HyperbolicGroups.Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! `grp.hyperbolic.false-paths`: a bent line is quasi-isometric to a line, but it is not
hyperbolic. -/

namespace Arche.Lessons.HyperbolicGroups.FalsePaths

open Arche.Lessons.HyperbolicGroups

/-- A quasi-isometry: bounded factors, bounded errors, and every point is near the image. -/
def QuasiIsometry {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ (∀ x x', dist x x' / C - C ≤ dist (f x) (f x') ∧
    dist (f x) (f x') ≤ C * dist x x' + C) ∧ ∀ y, ∃ x, dist y (f x) ≤ C

/-- `X = {(t, |t|)}` with the distance of the plane. -/
abbrev Bent : Type := {p : EuclideanSpace ℝ (Fin 2) // p 1 = |p 0|}

/-- The point `(t, |t|)`. -/
noncomputable def pt (t : ℝ) : Bent := ⟨!₂[t, |t|], by simp⟩

/-- `f(t, |t|) = t`. -/
def f (p : Bent) : ℝ := p.1 0

lemma f_pt (t : ℝ) : f (pt t) = t := by simp [f, pt]

lemma pt_f (p : Bent) : pt (f p) = p := by
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [f, pt]
  · simpa [f, pt] using p.2.symm

lemma dist_pt (s t : ℝ) : dist (pt s) (pt t) = √((s - t) ^ 2 + (|s| - |t|) ^ 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp [pt, Real.dist_eq, sq_abs]

lemma dist_eq {s t c : ℝ} (hc : 0 ≤ c) (h : (s - t) ^ 2 + (|s| - |t|) ^ 2 = c ^ 2) :
    dist (pt s) (pt t) = c := by
  rw [dist_pt, h, Real.sqrt_sq hc]

/-- `|t - t'| ≤ d ≤ √2 |t - t'|`. -/
lemma bounds (p q : Bent) : |f p - f q| ≤ dist p q ∧ dist p q ≤ √2 * |f p - f q| := by
  have e : dist p q = √((f p - f q) ^ 2 + (|f p| - |f q|) ^ 2) := by
    rw [← dist_pt, pt_f, pt_f]
  have h : (|f p| - |f q|) ^ 2 ≤ (f p - f q) ^ 2 :=
    sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)
  rw [e]
  constructor
  · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (|f p| - |f q|)])
  · rw [← Real.sqrt_sq (abs_nonneg (f p - f q)), ← Real.sqrt_mul (by norm_num), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith)

lemma f_bijective : Function.Bijective f :=
  ⟨fun p q h => by rw [← pt_f p, ← pt_f q, h], fun t => ⟨pt t, f_pt t⟩⟩

lemma f_quasi : QuasiIsometry f := by
  refine ⟨2, by norm_num, fun p q => ?_, fun y => ⟨pt y, by simp [f_pt]⟩⟩
  obtain ⟨a, b⟩ := bounds p q
  rw [Real.dist_eq]
  have two : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have c := mul_le_mul_of_nonneg_right two (abs_nonneg (f p - f q))
  have d := dist_nonneg (x := p) (y := q)
  constructor <;> linarith

/-- The product in the line: `0` if `w` lies between `x` and `y`. -/
lemma between {x y w : ℝ} (h : x ≤ w ∧ w ≤ y ∨ y ≤ w ∧ w ≤ x) : gp x y w = 0 := by
  unfold gp
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · rw [abs_of_nonpos (by linarith : x - w ≤ 0), abs_of_nonneg (by linarith : 0 ≤ y - w),
      abs_of_nonpos (by linarith : x - y ≤ 0)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - w), abs_of_nonpos (by linarith : y - w ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    ring

/-- The product in the line: the smaller distance if `x` and `y` are on one side of `w`. -/
lemma oneSide {x y w : ℝ} (h : w ≤ x ∧ w ≤ y ∨ x ≤ w ∧ y ≤ w) :
    gp x y w = min |x - w| |y - w| := by
  unfold gp
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - w), abs_of_nonneg (by linarith : 0 ≤ y - w)]
    rcases le_total x y with l | l
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith : x - y ≤ 0)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - y)]; ring
  · rw [abs_of_nonpos (by linarith : x - w ≤ 0), abs_of_nonpos (by linarith : y - w ≤ 0)]
    rcases le_total x y with l | l
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith : x - y ≤ 0)]; ring
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - y)]; ring

/-- The line is `0`-hyperbolic. -/
theorem line : Hyp ℝ 0 := by
  refine ⟨le_rfl, fun x y z w => ?_⟩
  rw [sub_zero]
  have same (h : w ≤ x ∧ w ≤ y ∨ x ≤ w ∧ y ≤ w) :
      min (gp x z w) (gp z y w) ≤ gp x y w := by
    rw [oneSide h]
    exact min_le_min (gp_le_left x z w) (gp_le_right z y w)
  have apart (h : x ≤ w ∧ w ≤ y ∨ y ≤ w ∧ w ≤ x) :
      min (gp x z w) (gp z y w) ≤ gp x y w := by
    rw [between h]
    have : gp x z w = 0 ∨ gp z y w = 0 := by
      rcases h with ⟨h, k⟩ | ⟨h, k⟩ <;> rcases le_total z w with l | l
      · exact .inr (between (.inl ⟨l, k⟩))
      · exact .inl (between (.inl ⟨h, l⟩))
      · exact .inl (between (.inr ⟨l, k⟩))
      · exact .inr (between (.inr ⟨h, l⟩))
    rcases this with e | e
    · exact (min_le_left _ _).trans e.le
    · exact (min_le_right _ _).trans e.le
  rcases le_total x w with a | a <;> rcases le_total y w with b | b
  · exact same (.inr ⟨a, b⟩)
  · exact apart (.inl ⟨a, b⟩)
  · exact apart (.inr ⟨b, a⟩)
  · exact same (.inl ⟨a, b⟩)

/-- The six distances between `o`, `x`, `y`, `z`. -/
lemma distances {n : ℝ} (hn : 0 ≤ n) :
    dist (pt (-n)) (pt n) = 2 * n ∧ dist (pt (2 * n)) (pt 0) = 2 * √2 * n ∧
    dist (pt (-n)) (pt (2 * n)) = √10 * n ∧ dist (pt n) (pt 0) = √2 * n ∧
    dist (pt n) (pt (2 * n)) = √2 * n ∧ dist (pt (-n)) (pt 0) = √2 * n := by
  have t : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have u : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have a : |n| = n := abs_of_nonneg hn
  have b : |2 * n| = 2 * n := abs_of_nonneg (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply dist_eq (by positivity) <;>
    simp only [abs_neg, abs_zero, a, b, mul_pow, t, u] <;> ring

/-- `ε = 2 + √2 - √10 > 0`. -/
lemma gap : 0 < 2 + √2 - √10 := by
  have : √10 < 2 + √2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.one_lt_sqrt_two]
  linarith

/-- The bent line is not hyperbolic. -/
theorem notHyp : ¬∃ δ, Hyp Bent δ := by
  rintro ⟨δ, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * δ / (2 + √2 - √10))
  rw [div_lt_iff₀ gap] at hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨xy, zo, xz, yo, yz, xo⟩ := distances n0
  have ineq := h.four (pt (-n)) (pt n) (pt (2 * n)) (pt 0)
  rw [xy, zo, xz, yo, yz, xo] at ineq
  have big : √2 * n + √2 * n ≤ √10 * n + √2 * n := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 10 by norm_num)
    nlinarith
  rw [max_eq_left big] at ineq
  nlinarith

/-- In the bent line there is no geodesic from `(-n,n)` to `(n,n)`, `n ≥ 1`. -/
theorem noGeodesic {n : ℝ} (hn : 1 ≤ n) : ¬∃ T γ, Geodesic T γ (pt (-n)) (pt n) := by
  rintro ⟨T, γ, g⟩
  have L := (distances (show 0 ≤ n by linarith)).1
  have par := g.par
  rw [L] at par
  obtain ⟨t, ht, t1, t2⟩ := par.meets (1 / 2) (by norm_num) (by linarith)
  have a := g.iso t ht 0 par.zero
  have b := g.iso t ht (2 * n) par.last
  have fin := g.finish
  rw [L] at fin
  rw [g.start, sub_zero, abs_of_nonneg (by linarith : 0 ≤ t)] at a
  rw [fin, abs_of_nonpos (by linarith : t - 2 * n ≤ 0)] at b
  rw [← pt_f (γ t), dist_pt, abs_neg, abs_of_nonneg (by linarith : 0 ≤ n)] at a
  rw [← pt_f (γ t), dist_pt, abs_of_nonneg (by linarith : 0 ≤ n)] at b
  set s := f (γ t)
  have a2 := Real.sq_sqrt (show 0 ≤ (s - -n) ^ 2 + (|s| - n) ^ 2 by positivity)
  have b2 := Real.sq_sqrt (show 0 ≤ (s - n) ^ 2 + (|s| - n) ^ 2 by positivity)
  rw [a] at a2
  rw [b] at b2
  have e : s = t - n := by
    have : n * (s - (t - n)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have z : |s| - n = 0 := by
    rw [e] at a2
    exact pow_eq_zero_iff two_ne_zero |>.mp (by rw [e]; linarith)
  rcases abs_cases s with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- grp.hyperbolic.false-paths.witness -/
theorem witness :
    (Function.Bijective f ∧ (∀ p q : Bent, |f p - f q| ≤ dist p q ∧
      dist p q ≤ √2 * |f p - f q|) ∧ QuasiIsometry f ∧ Hyp ℝ 0 ∧ ¬∃ δ, Hyp Bent δ) ∧
    (¬∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y), QuasiIsometry f →
      (∃ δ, Hyp Y δ) → ∃ δ, Hyp X δ) ∧
    ∀ n : ℝ, 1 ≤ n → ¬∃ T γ, Geodesic T γ (pt (-n)) (pt n) :=
  ⟨⟨f_bijective, bounds, f_quasi, line, notHyp⟩,
    fun h => notHyp (h Bent ℝ f f_quasi ⟨0, line⟩), fun _ => noGeodesic⟩

end Arche.Lessons.HyperbolicGroups.FalsePaths

